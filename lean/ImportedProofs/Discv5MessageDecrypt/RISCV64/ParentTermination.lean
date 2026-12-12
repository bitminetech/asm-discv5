import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentSafety

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList)
open Crypto.AES128CTR.RISCV64 (expandBudget encrypt4Budget)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerLocalPath PeerWrite ScheduledCopyPath applyPeer)

set_option maxRecDepth 24000
set_option maxHeartbeats 9500000

inductive NativeTransition : RegisterMachine → RegisterMachine → Prop where
  | scalar {s out : RegisterMachine} {ast : instruction}
      (ran : stepScalar.run s = .ok (some ast) out) : NativeTransition s out
  | copy {s out : RegisterMachine} {base : Addr} {event : Discv5.Copy.RISCV64.Access}
      (ran : Discv5.Copy.RISCV64.Retires base s [event] out) : NativeTransition s out

inductive RetirementPath (layout : TranslatedMemory) (ordinary : Addr → Prop) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) → RegisterMachine → Prop where
  | nil (s : RegisterMachine) : RetirementPath layout ordinary s [] s
  | cons {s mid out : RegisterMachine} {peer : Option (PeerWrite layout ordinary)}
      {peers : List (Option (PeerWrite layout ordinary))}
      (step : NativeTransition (applyPeer s peer) mid) (tail : RetirementPath layout ordinary mid peers out) :
      RetirementPath layout ordinary s (peer :: peers) out

theorem local_retirements {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkedImage} {base : Addr}
    {s t : RegisterMachine} {peers : List (Option (PeerWrite layout ordinary))} {events : List Access}
    {sites : List Discv5.LogDistance.RISCV64.Site}
    (path : ScheduledLocal layout ordinary linked base s peers sites events t) :
    RetirementPath layout ordinary s peers t := by
  induction path with
  | nil => exact .nil _
  | cons _ _ _ _ retired _ _ _ ih => exact .cons (.scalar retired) ih

theorem scalar_retirements {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {s t : RegisterMachine} {peers : List (Option (PeerWrite layout ordinary))} {asts : List instruction}
    (path : PeerLocalPath layout ordinary s peers asts t) : RetirementPath layout ordinary s peers t := by
  induction path with
  | nil => exact .nil _
  | cons retired _ _ ih => exact .cons (.scalar retired) ih

theorem copy_retirements {layout : TranslatedMemory} {ordinary : Addr → Prop} {base : Addr}
    {s t : RegisterMachine} {peers : List (Option (PeerWrite layout ordinary))}
    {events : List Discv5.Copy.RISCV64.Access}
    (path : ScheduledCopyPath layout ordinary base s peers events t) : RetirementPath layout ordinary s peers t := by
  induction path with
  | nil => exact .nil _
  | cons retired _ ih => exact .cons (.copy retired) ih

theorem RetirementPath.append {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {s m out : RegisterMachine} {first rest : List (Option (PeerWrite layout ordinary))}
    (one : RetirementPath layout ordinary s first m) (two : RetirementPath layout ordinary m rest out) :
    RetirementPath layout ordinary s (first ++ rest) out := by
  induction one with
  | nil => exact two
  | cons step _ ih => exact .cons step (ih two)

theorem peer_span_append {layout : TranslatedMemory} {ordinary : Addr → Prop} (plan : PeerPlan layout ordinary)
    (tick first rest : Nat) : peerSpan plan tick first ++ peerSpan plan (tick+first) rest =
      peerSpan plan tick (first+rest) := by
  apply List.ext_getElem
  · simp only [List.length_append, peerSpan_length]
  · intro n h₁ h₂
    simp only [peerSpan, List.getElem_map, List.getElem_range]
    by_cases fits : n < first
    · rw [List.getElem_append_left (by simpa only [List.length_map, List.length_range] using fits)]
      simp
    · rw [List.getElem_append_right (by simpa only [List.length_map, List.length_range] using Nat.le_of_not_lt fits)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      congr 1
      omega

theorem RetirementPath.thenSpan {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {plan : PeerPlan layout ordinary} {tick first rest : Nat} {s m out : RegisterMachine}
    (one : RetirementPath layout ordinary s (peerSpan plan tick first) m)
    (two : RetirementPath layout ordinary m (peerSpan plan (tick+first) rest) out) :
    RetirementPath layout ordinary s (peerSpan plan tick (first+rest)) out := by
  rw [← peer_span_append]
  exact one.append two

theorem status_ticks (linked : LinkedImage) (s : CPU) : (statusSites linked s).length ≤ 3 := by
  unfold statusSites
  split <;> simp

def openingBudget (packet : ByteList) (header : Header) : Nat :=
  let n := (sealed packet.bytes header).size - 16
  180 + expandBudget + encrypt4Budget + (AES128GHASH.RV64.callCode header.associated.size).length +
    (AES128GHASH.RV64.callCode n).length + (AES128GHASH.RV64.callCode 16).length +
    110 + (344 + encrypt4Budget) * ((n+63)/64)

def wrapperBudget (packet : ByteList) (header : Header) : Nat :=
  if (sealed packet.bytes header).size < 17 then 40 else 62 + copyTicks packet header + openingBudget packet header

theorem short_retirements {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkedImage} {s : CPU}
    {plan : PeerPlan layout ordinary} {tick : Nat} {m out : RegisterMachine} {events : List Access}
    (run : ShortRun layout ordinary linked s plan tick m out events) :
    RetirementPath layout ordinary m (peerSpan plan tick 16) out := by
  obtain ⟨_,_,_,status,restore,ret,_⟩ := run
  have one : RetirementPath layout ordinary m (peerSpan plan tick 1) _ := local_retirements status
  have middle := one.thenSpan (local_retirements restore)
  have last : RetirementPath layout ordinary _ (peerSpan plan (tick + (1+14)) 1) out := local_retirements ret
  exact middle.thenSpan last

theorem long_retirements {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkedImage} {s : CPU}
    {packet : ByteList} {header : Header} {key : AES128Key} {capacity : Nat}
    {plan : PeerPlan layout ordinary} {tick : Nat} {m out : RegisterMachine} {events : List Access}
    (run : LongRun layout ordinary linked s packet header key capacity plan tick m out events) :
    ∃ n ≤ 36 + copyTicks packet header + openingBudget packet header,
      RetirementPath layout ordinary m (peerSpan plan tick n) out := by
  obtain ⟨_,_,_,_,_,_,_,result,_,call,opening,prep,invokeCopy,copy,_,openArgs,invokeOpen,_,_,_,_,_,_,_,sealedEq,aadEq,_,_,bound,_,gcm,_,_,_,_,status,restore,ret,_,_⟩ := run
  have low : Open.budget call = openingBudget packet header := by
    simp only [Open.budget, Open.authBudget, openingBudget, sealedEq, aadEq]
    rfl
  have one := local_retirements prep
  have two : RetirementPath layout ordinary _ (peerSpan plan (tick+11) 1) _ := scalar_retirements invokeCopy
  have three : RetirementPath layout ordinary m (peerSpan plan tick (12 + copyTicks packet header)) _ := (one.thenSpan two).thenSpan (copy_retirements copy)
  have four : RetirementPath layout ordinary m (peerSpan plan tick (12 + copyTicks packet header + 5)) _ := three.thenSpan (rest := 5) (by simpa only [Nat.add_assoc] using local_retirements openArgs)
  have five : RetirementPath layout ordinary m (peerSpan plan tick (12 + copyTicks packet header + 6)) _ := four.thenSpan (rest := 1) (by
    simpa only [Nat.add_assoc] using scalar_retirements invokeOpen)
  have six := five.thenSpan (rest := opening.length) (by simpa only [Nat.add_assoc] using scalar_retirements gcm)
  have seven := six.thenSpan (rest := (statusSites linked result).length) (by
    simpa only [Nat.add_assoc] using scalar_retirements status)
  have eight := seven.thenSpan (rest := 14) (by simpa only [Nat.add_assoc] using local_retirements restore)
  have nine := eight.thenSpan (rest := 1) (by simpa only [Nat.add_assoc, peerSpan, List.range_one, List.map_cons,
    List.map_nil, Nat.add_zero] using local_retirements ret)
  exact ⟨(12 + copyTicks packet header + 6 + opening.length + (statusSites linked result).length + 14 + 1), by have := status_ticks linked result; omega, nine⟩

theorem whole_retirements {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkedImage} {s : CPU}
    {packet : ByteList} {header : Header} {key : AES128Key} {capacity : Nat}
    {plan : PeerPlan layout ordinary} {tick : Nat} {m out : RegisterMachine} {events : List Access}
    (run : WholeRun layout ordinary linked s packet header key capacity m plan tick events out) :
    ∃ n ≤ wrapperBudget packet header, RetirementPath layout ordinary m (peerSpan plan tick n) out := by
  obtain ⟨_,_,⟨_,setup,guard⟩,_,tail⟩ := run
  have one := local_retirements setup
  by_cases short : (sealed packet.bytes header).size < 17
  · rw [if_pos short] at tail
    have two := one.thenSpan (rest := 4) (by simpa only [guardTicks, if_pos short] using scalar_retirements guard)
    exact ⟨40, by simp [wrapperBudget, short], two.thenSpan (short_retirements tail)⟩
  · rw [if_neg short] at tail
    have two := one.thenSpan (rest := 6) (by simpa only [guardTicks, if_neg short] using scalar_retirements guard)
    obtain ⟨n,bound,finish⟩ := long_retirements tail
    exact ⟨26+n, by simp only [wrapperBudget, if_neg short]; omega, two.thenSpan finish⟩

#print axioms whole_retirements
end Discv5.MessageDecrypt.RISCV64
