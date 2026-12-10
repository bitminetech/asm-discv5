import Proofs.Discv5SessionPutARM64AllCode
import Proofs.Discv5SessionPutARM64AllData
import Proofs.Discv5SessionPutARM64AllWrite
import Proofs.Discv5SessionPutARM64PeerPublic
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

def EntryProtected (base : Address) (s : State) (p : Address) : Prop :=
  PublicLookupRegion base s p ∨ EntryDataRegion base s p ∨
  (∃ i : Site, ∃ j < 4, p = sitePC base i + BitVec.ofNat 64 j) ∨
  Discv5.SessionFind.ARM64.CodeRegion (findEntryProxy base s) p ∨
  Discv5.Copy.ARM64.Within (sitePC base (38 : Site)+(-7112#64)) 48 p

theorem entry_policy_disjoint_peer {base stop : Address} {s : State} {other : Memory}
    (original : EntryPolicy base stop s)
    (peer : EntryPolicy base stop {s with mem := other})
    (stable : ∀ p, EntryProtected base s p → other.cells p = s.mem.cells p) :
    ∃ trace t u, Replay base stop s trace t ∧ Replay base stop {s with mem := other} trace u ∧
      t.pc = stop ∧ u.pc = stop ∧ t.readReg64 .x0 = u.readReg64 .x0 ∧
      (∀ e ∈ trace, TraceCode base s e) ∧
      (∀ e ∈ trace, ∀ p w, (e.read = some (p,w) ∨ e.write = some (p,w)) → ∀ i < w,
        EntryDataRegion base s (p+BitVec.ofNat 64 i)) ∧
      (∀ e ∈ trace, ∀ p w, e.write = some (p,w) → ∀ i < w,
        EntryWriteRegion base s (p+BitVec.ofNat 64 i)) ∧
      (∀ p, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 p →
        ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains p →
        ¬Discv5.Zero.ARM64.Within (selectedAtEntry s) 112 p → t.mem.cells p = s.mem.cells p) ∧
      (∀ x xs y ys, Replay base stop s xs x → Replay base stop {s with mem := other} ys y → xs.length = ys.length → xs = ys) := by
  have pub := entry_peer_public_of_stable s other (fun p h => stable p (Or.inl h))
  obtain ⟨trace,t,u,run,peerRun,facts,peerFacts,loans,stopA,stopB,ret,prefixEq,otherFacts⟩ :=
    entry_policy_equal_events original peer pub
  refine ⟨trace,t,u,run,peerRun,stopA,stopB,ret,entry_trace_code original.pc loans,
    entry_trace_data_regions loans,entry_trace_write_regions loans,?_,fun x xs y ys r1 r2 len => prefixEq x y xs ys r1 r2 len⟩
  exact facts.2.2.2.2.2.2.2.1
theorem entry_trace_protected {base stop : Address} {a b za zb : State} {trace : List Access}
    (pc : a.pc = sitePC base (0 : Site)) (loans : EntryEventLoans base stop a b trace za zb) :
    ∀ e ∈ trace,
      (∀ j < 4, EntryProtected base a (e.pc+BitVec.ofNat 64 j)) ∧
      (∀ p w, (e.read = some (p,w) ∨ e.write = some (p,w)) →
        ∀ j < w, EntryProtected base a (p+BitVec.ofNat 64 j)) := by
  intro e he
  constructor
  · intro j hj
    rcases entry_trace_code pc loans e he with caller | child | copy
    · obtain ⟨k,eq⟩ := caller
      right; right; left; exact ⟨k,j,hj,by rw [eq]⟩
    · right; right; right; left; exact child j hj
    · right; right; right; right; exact copy j hj
  · intro p w access j hj
    right; left
    exact entry_trace_data_regions loans e he p w access j hj

theorem peer_writes_do_not_touch_trace {base stop : Address} {a b za zb : State} {trace : List Access}
    (pc : a.pc = sitePC base (0 : Site)) (loans : EntryEventLoans base stop a b trace za zb)
    (peerWrites : Address → Prop)
    (disjoint : ∀ p, peerWrites p → ¬EntryProtected base a p) :
    ∀ e ∈ trace,
      (∀ j < 4, ¬peerWrites (e.pc+BitVec.ofNat 64 j)) ∧
      (∀ p w, (e.read = some (p,w) ∨ e.write = some (p,w)) →
        ∀ j < w, ¬peerWrites (p+BitVec.ofNat 64 j)) := by
  intro e he
  obtain ⟨code,data⟩ := entry_trace_protected pc loans e he
  exact ⟨fun j hj h => disjoint _ h (code j hj),
    fun p w access j hj h => disjoint _ h (data p w access j hj)⟩
end Discv5.SessionPut.ARM64
