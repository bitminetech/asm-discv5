import ImportedProofs.Discv5LookupAdvance.Allocation

namespace Discv5.LookupAdvance
open RequestDispatch
open RequestStart (Allocated vacant)
open SendMessage (Layout Within offsets_apart offset_within disjoint_flip)
open Crypto.Baseline (Region Address)
open Arm64 (Memory)
open PacketEncode (SameBytes)
open NodesPack (after)

variable {l : Layout} {i : SendMessage.Input} {m n : Memory} {code : Address → Prop}
  {a : RequestStart.Args} {j : Fin 32}

def args (l : Layout) (k : Fin 4) (r : Fin 16)
    (pair : Word × Word) : RequestStart.Args :=
  ⟨(candidateArea l k r).base,tag k,pair.2,pair.1⟩

theorem request_data (g : Space l i code) (data : Core m l i)
    (k : Fin 4) (r : Fin 16) (target id : LogDistance.NodeId)
    (peer : Node m (candidateArea l k r).base i) :
    RequestStart.EntryData l (args l k r (LookupDistances.reference target id)) i code m := by
  have sub : Within (candidateArea l k r) l.stateArea :=
    offset_within g.valid.state.1
      (by change 238000 + 1848*k.val + 56 + 112*r.val + 104 ≤ 245392; omega) (by decide)
  refine ⟨g,?_,data,peer,candidate_source g.valid k r,?_⟩
  · let d := LogDistance.reference target id
    have bound : (LookupDistances.distances d).length ≤ 3 := by
      simp only [LookupDistances.distances,List.length_cons,List.length_take]
      omega
    change (BitVec.ofNat 64 (LookupDistances.distances d).length).toNat ≤ 3
    exact Nat.le_trans (Nat.mod_le _ _) bound
  · exact fun q hit => (g.frame q hit.2).1 (sub.2 q hit.1)

theorem stable_lookup (v : l.Valid i) (out : SendMessage.Functional l i m n) (k : Fin 4) :
    SameBytes m n (lookupArea l k) := by
  have len : l.stateArea.bytes = 245392 := rfl
  exact NodesPack.session_frame v out.state (lookup_inside v k)
    (disjoint_flip (offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)))
    (disjoint_flip (offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)))

theorem allocated_lookup (out : Allocated l a i code j m n) (k : Fin 4) :
    SameBytes m n (lookupArea l k) := by
  obtain ⟨u,snap,started⟩ := out.sent
  obtain ⟨s,t,installed,delivered⟩ := started.emitted
  have g := snap.entry.space
  have v := g.valid
  have len : l.stateArea.bytes = 245392 := rfl
  have sub := lookup_inside v k
  have upper : (requestCounter l).Disjoint (lookupArea l k) :=
    offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)
  have slots : (requestTable l).Disjoint (lookupArea l k) :=
    offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)
  have space : Space (selectSlot l j) (RequestStart.packet l a i u) code :=
    (g.selected j).packet (RequestStart.message_valid snap.entry.ok)
  have keep := stable_lookup space.valid delivered.sent.result k
  have before := (save_stable g snap.save).state.inside sub
  refine before.trans ⟨sub.1,?_⟩
  intro q hit
  have state := sub.2 q hit
  have area : Reply.footprint l code q := .inr (.inr (.inr (.inl state)))
  have noStack : ¬ l.stack.Contains q := fun h => v.stackState q ⟨h,state⟩
  have noSlot : ¬ (record l j.val).Contains q :=
    fun h => slots q ⟨(inside_table v j.isLt).2 q h,hit⟩
  have edit := installed.changed q area noStack (fun h => upper q ⟨h,hit⟩) noSlot
  have nonce := delivered.frame space q area noStack noSlot
  exact nonce.trans ((keep.byte q hit).trans edit)

theorem outcome_lookup (g : Space l i code) (out : RequestStart.Outcome l a i code m n)
    (k : Fin 4) : SameBytes m n (lookupArea l k) := by
  rcases out with ⟨_,frame⟩ | ⟨slot,done⟩
  · exact (save_stable g frame).state.inside (lookup_inside g.valid k)
  · exact allocated_lookup done k

end Discv5.LookupAdvance
