import Target
import Mathlib

private def EdgeRun {V : Type} (G : V → V → ℤ → Prop) : V → List V → List ℤ → Prop
  | _, [], [] => True
  | a, b :: vertices, w :: weights => G a b w ∧ EdgeRun G b vertices weights
  | _, _, _ => False

private theorem edgeRun_iff {V : Type} (G : V → V → ℤ → Prop) (a : V)
    (vertices : List V) (weights : List ℤ) :
    EdgeRun G a vertices weights ↔ exchangeEdgeChain G (a :: vertices) weights := by
  induction vertices generalizing a weights with
  | nil => cases weights <;> simp [EdgeRun, exchangeEdgeChain]
  | cons b tail ih =>
    cases weights with
    | nil => simp [EdgeRun, exchangeEdgeChain]
    | cons w rest =>
      simp only [EdgeRun, ih, exchangeEdgeChain, List.length_cons, List.drop_succ_cons,
        List.drop_zero, List.zip_cons_cons, List.mem_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨hab, hlen, ht⟩
        refine ⟨hlen, ?_⟩
        rintro e (rfl | he)
        · exact hab
        · exact ht e he
      · rintro ⟨hlen, he⟩
        exact ⟨he _ (Or.inl rfl), hlen, fun e h => he e (Or.inr h)⟩

private theorem edgeRun_append {V : Type} {G : V → V → ℤ → Prop}
    (start finish : V) (inside tail : List V) (first second : List ℤ)
    (hfirst : EdgeRun G start (inside ++ [finish]) first)
    (hsecond : EdgeRun G finish tail second) :
    EdgeRun G start (inside ++ finish :: tail) (first ++ second) := by
  induction inside generalizing start first with
  | nil =>
    cases first with
    | nil => simp [EdgeRun] at hfirst
    | cons w rest =>
      cases rest with
      | nil => exact ⟨hfirst.1, hsecond⟩
      | cons v ws => exact hfirst.2.elim
  | cons mid rest ih =>
    cases first with
    | nil => simp [EdgeRun] at hfirst
    | cons w ws => exact ⟨hfirst.1, ih mid ws hfirst.2⟩

private theorem edgeRun_reverse {V : Type} {G : V → V → ℤ → Prop}
    (hsymm : ∀ a b w, G a b w → G b a w)
    (a b : V) (vertices : List V) (weights : List ℤ)
    (h : EdgeRun G a (vertices ++ [b]) weights) :
    EdgeRun G b (vertices.reverse ++ [a]) weights.reverse := by
  induction vertices generalizing a weights with
  | nil =>
    cases weights with
    | nil => simp [EdgeRun] at h
    | cons w ws =>
      cases ws with
      | nil => exact ⟨hsymm _ _ _ h.1, trivial⟩
      | cons x xs => exact h.2.elim
  | cons v vs ih =>
    cases weights with
    | nil => simp [EdgeRun] at h
    | cons w ws =>
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
        edgeRun_append b v vs.reverse [a] ws.reverse [w]
          (ih v ws h.2) (show EdgeRun G v [a] [w] from ⟨hsymm _ _ _ h.1, trivial⟩)

private theorem piece_vertices_reverse {V : Type} (a b : V) (p : ExchangePiece V) :
    exchangeVertices b a ⟨p.interior.reverse, p.weights.reverse⟩ =
      (exchangeVertices a b p).reverse := by
  simp [exchangeVertices, List.reverse_cons, List.reverse_append]

private theorem reverse_piece_path {V : Type} {G : V → V → ℤ → Prop}
    (hr : ∀ a b w, G a b w → G b a w) (a b : V) (p : ExchangePiece V)
    (hp : exchangePath G a b p) :
    exchangePath G b a ⟨p.interior.reverse, p.weights.reverse⟩ := by
  refine ⟨?_, ?_⟩
  · rw [piece_vertices_reverse]
    exact List.nodup_reverse.mpr hp.1
  · exact (edgeRun_iff G b _ _).mp
      (edgeRun_reverse hr a b p.interior p.weights ((edgeRun_iff G a _ _).mpr hp.2))

private theorem piece_head_mem {V : Type} (a b : V) (p : ExchangePiece V) :
    a ∈ exchangeVertices a b p := by simp [exchangeVertices]

private theorem piece_last_mem {V : Type} (a b : V) (p : ExchangePiece V) :
    b ∈ exchangeVertices a b p := by simp [exchangeVertices]

private theorem piece_weights_pos {V : Type} {G : V → V → ℤ → Prop}
    {a b : V} {p : ExchangePiece V} (hp : exchangePath G a b p) : 0 < p.weights.length := by
  have h := hp.2.1
  simp [exchangeVertices] at h
  omega

private theorem piece_dropLast_nodup {V : Type} {G : V → V → ℤ → Prop}
    {a b : V} {p : ExchangePiece V} (hp : exchangePath G a b p) : (a :: p.interior).Nodup := by
  have h := hp.1
  have he : exchangeVertices a b p = (a :: p.interior) ++ [b] := rfl
  rw [he, List.nodup_append'] at h
  exact h.1

private theorem piece_last_not_mem_dropLast {V : Type} {G : V → V → ℤ → Prop}
    {a b : V} {p : ExchangePiece V} (hp : exchangePath G a b p) : b ∉ a :: p.interior := by
  have h := hp.1
  have he : exchangeVertices a b p = (a :: p.interior) ++ [b] := rfl
  rw [he, List.nodup_append'] at h
  exact fun hb => h.2.2 hb (by simp)

private theorem piece_prefix_mem {V : Type} {a b : V} {p : ExchangePiece V} {u : V}
    (h : u ∈ a :: p.interior) : u ∈ exchangeVertices a b p := by
  simp only [exchangeVertices, List.mem_cons, List.mem_append] at h ⊢
  exact h.imp_right Or.inl

private theorem exchange_three_pieces {V : Type} {G : V → V → ℤ → Prop}
    (a b c : V) (p q r : ExchangePiece V)
    (hp : exchangePath G a b p) (hq : exchangePath G b c q) (hr : exchangePath G c a r)
    (hpq : exchangeMeetOnly (exchangeVertices a b p) (exchangeVertices b c q) b)
    (hqr : exchangeMeetOnly (exchangeVertices b c q) (exchangeVertices c a r) c)
    (hpr : exchangeMeetOnly (exchangeVertices a b p) (exchangeVertices c a r) a) :
    exchangeCycle G (a :: (p.interior ++ [b] ++ q.interior ++ [c] ++ r.interior ++ [a]))
      (p.weights ++ q.weights ++ r.weights) := by
  let pre := (a :: p.interior) ++ (b :: q.interior) ++ (c :: r.interior)
  have he : (a :: (p.interior ++ [b] ++ q.interior ++ [c] ++ r.interior ++ [a])) =
      pre ++ [a] := by simp [pre, List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := piece_weights_pos hp
    have h2 := piece_weights_pos hq
    have h3 := piece_weights_pos hr
    simp only [List.length_append]
    omega
  · rw [he, List.getLast?_concat]
    simp [pre]
  · rw [he, List.dropLast_concat]
    simp only [pre, List.nodup_append']
    refine ⟨⟨piece_dropLast_nodup hp, piece_dropLast_nodup hq, ?_⟩,
      piece_dropLast_nodup hr, ?_⟩
    · intro u hua hub
      have hu := hpq u (piece_prefix_mem (b := b) hua) (piece_prefix_mem (b := c) hub)
      exact piece_last_not_mem_dropLast hp (hu ▸ hua)
    · intro u hu huc
      rw [List.mem_append] at hu
      rcases hu with hua | hub
      · have h := hpr u (piece_prefix_mem (b := b) hua) (piece_prefix_mem (b := a) huc)
        exact piece_last_not_mem_dropLast hr (h ▸ huc)
      · have h := hqr u (piece_prefix_mem (b := c) hub) (piece_prefix_mem (b := a) huc)
        exact piece_last_not_mem_dropLast hq (h ▸ hub)
  · apply (edgeRun_iff G a _ _).mp
    have ep := (edgeRun_iff G a _ _).mpr hp.2
    have eq := (edgeRun_iff G b _ _).mpr hq.2
    have er := (edgeRun_iff G c _ _).mpr hr.2
    have eqr := edgeRun_append b c q.interior (r.interior ++ [a]) q.weights r.weights eq er
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      edgeRun_append a b p.interior (q.interior ++ c :: (r.interior ++ [a]))
        p.weights (q.weights ++ r.weights) ep eqr

theorem wishpool_solution : wishpool_target_prop := by
  intro V G hsym s x y A B R S Q c hA hB hR hS hQ hAR hBS hAS hBR hAQ hBQ hRQ hSQ hones
  dsimp only
  let Qr : ExchangePiece V := ⟨Q.interior.reverse, Q.weights.reverse⟩
  have hQr : exchangePath G y x Qr := reverse_piece_path hsym x y Q hQ
  have hBQr : exchangeMeetOnly (exchangeVertices s y B) (exchangeVertices y x Qr) y := by
    intro u hu hv
    rw [show exchangeVertices y x Qr = (exchangeVertices x y Q).reverse from piece_vertices_reverse _ _ _,
      List.mem_reverse] at hv
    exact hBQ u hu hv
  have hQrR : exchangeMeetOnly (exchangeVertices y x Qr) (exchangeVertices x s R) x := by
    intro u hu hv
    rw [show exchangeVertices y x Qr = (exchangeVertices x y Q).reverse from piece_vertices_reverse _ _ _,
      List.mem_reverse] at hu
    exact hRQ u hv hu
  have hQS : exchangeMeetOnly (exchangeVertices x y Q) (exchangeVertices y s S) y :=
    fun u hu hv => hSQ u hv hu
  have h1 := exchange_three_pieces s y x B Qr R hB hQr hR hBQr hQrR hBR
  have h2 := exchange_three_pieces s x y A Q S hA hQ hS hAQ hQS hAS
  have hsum : Q.weights.sum = (Q.weights.length : ℤ) := by
    have he : Q.weights = List.replicate Q.weights.length (1 : ℤ) :=
      (List.eq_replicate_iff).mpr ⟨rfl, hones⟩
    calc
      Q.weights.sum = (List.replicate Q.weights.length (1 : ℤ)).sum := congrArg List.sum he
      _ = _ := by simp
  have hpos := piece_weights_pos hQ
  have hposZ : (0 : ℤ) < (Q.weights.length : ℤ) := by exact_mod_cast hpos
  refine ⟨h1, h2, ?_, ?_⟩ <;> simp only [List.sum_append, List.sum_reverse] <;> omega
