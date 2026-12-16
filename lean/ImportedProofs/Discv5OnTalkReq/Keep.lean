import ImportedProofs.Discv5OnTalkReq.Frame

namespace Discv5.OnTalkReq
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Address)
open PacketEncode (SameBytes)
open Copy.ARM64 (readBytes readBytes_length)
set_option maxRecDepth 9000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
    {m n t u v w : Memory}

structure Appended (l : Layout) (code : Address → Prop) (id : Id) (u v : Memory) : Prop where
  write : v.read8 (destination l id) = 128
  outside : ∀ q, footprint l code q → q ≠ destination l id → v.read8 q = u.read8 q

structure KeptBytes (l : Layout) (i : Input) (id : Id) (code : Address → Prop)
    (m n w : Memory) : Prop where
  stable : Reply.Stable l m w
  input : Reply.Before w l i
  fields : readBytes w (Reply.payload l).base (response id).payload.length = (response id).payload
  saved : SameBytes n w (outer l)
  image : ∀ q, code q → w.read8 q = m.read8 q

theorem retained (g : Space l i id code) (data : Reply.Before m l i)
    (save : SaveFrame l code m n) (first : CallFrame l code n t)
    (finish : PartialFrame l code id t u) (store : Appended l code id u v)
    (second : CallFrame l code v w)
    (bytes : ∀ j (hj : j < (ReqidOut.reference id).length),
      u.read8 ((Reply.payload l).base + BitVec.ofNat 64 j) = (ReqidOut.reference id)[j]) :
    KeptBytes l i id code m n w := by
  have same : PartialFrame l code id n w := by
    intro q area st free
    have ne : q ≠ destination l id := fun e => free (e.symm ▸ g.last)
    exact (second _ area st).trans ((store.outside _ area ne).trans
      ((finish _ area st free).trans (first _ area st)))
  have preserved : Reply.Stable l m w := by
    apply protected_data g
    intro q d area st free
    exact (same _ area st free).trans (save _ area (g.data d).2.1)
  refine ⟨preserved,before g.inner.valid data preserved,?_,⟨g.outer_valid,?_⟩,?_⟩
  · apply List.ext_getElem
    · rw [readBytes_length]
    intro j hj _
    rw [readBytes_length] at hj
    rw [Reply.read_index _ _ _ _ hj]
    have hit := g.field_byte j hj
    obtain ⟨area,_,st⟩ := g.data (.inr (.inl (g.inner.source.2 _ hit)))
    rw [second _ area st]
    change _ = (ReqidOut.reference id ++ [128])[j]'_
    rw [length] at hj
    by_cases earlier : j < (ReqidOut.reference id).length
    · rw [List.getElem_append_left earlier,store.outside _ area (g.distinct j earlier)]
      exact bytes _ earlier
    · have eq : j = (ReqidOut.reference id).length := by omega
      subst j
      simp only [List.getElem_append_right (Nat.le_refl (ReqidOut.reference id).length),Nat.sub_self,List.getElem_cons_zero]
      exact store.write
  · intro q hit
    obtain ⟨f,a,b⟩ := g.text (.inr hit)
    exact same q f a b
  · intro q hit
    obtain ⟨f,a,b⟩ := g.text (.inl hit)
    exact (same q f a b).trans (save q f (g.separate _ hit))

end Discv5.OnTalkReq
