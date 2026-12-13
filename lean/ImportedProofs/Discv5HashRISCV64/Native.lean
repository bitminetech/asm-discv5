import ImportedProofs.Discv5HashRISCV64.Deterministic
import ImportedProofs.Discv5ReseedRISCV64.NativeOutput

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 2300000
set_option maxRecDepth 1000000

def stackExtent (s : CPU) : Nat := if s.reg 13 = 0 then 928 else 880

def physicalWritable (layout : TranslatedMemory) (s : CPU) (p : Addr) : Prop :=
  (∃ i < stackExtent s, layout.backing (s.reg 2 - BitVec.ofNat 64 (stackExtent s) + BitVec.ofNat 64 i) = p) ∨
  (∃ i < 32, layout.backing (s.reg 12 + BitVec.ofNat 64 i) = p)

structure NativeEntry (layout : TranslatedMemory) (ordinary : Addr → Prop) (placement : Placement)
    (linked : LinkedImage) (s : CPU) (native : RegisterMachine) : Prop where
  geometry : PrefixGeometry s
  stack : stackExtent s ≤ (s.reg 2).toNat
  count : (s.reg 11).toNat ≤ 304
  returnEven : (s.reg 1).toNat % 2 = 0
  pc : s.pc = wrappedAddress linked
  code : WrapperLoaded linked (wrappedAddress linked) s.mem
  executable : s.mem.canExec (wrappedAddress linked) 104 = true
  platform : PeerPlatform layout ordinary native s
  view : VirtualState layout native s
  copy : PlatformCopy layout ordinary placement linked s native
  digest : RawDigestLoans layout ordinary linked s native
  outputObserved : ∀ i : Fin 32, layout.observed (s.reg 12 + BitVec.ofNat 64 i.val)
  owned : ∀ p, layout.owned p → physicalWritable layout s p

def noPeers (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (linked : LinkedImage) (s : CPU) : HashSchedule layout ordinary linked s where
  setup :=
    { prologue := List.replicate (prefixBlock linked).length none
      prefixLength := List.length_replicate
      enterCopy := none
      copy := List.replicate (7 * (s.reg 11).toNat + 2) none
      copyLength := List.length_replicate
      args := List.replicate (digestArgsBlock linked).length none
      argsLength := List.length_replicate
      selector := none
      enterDigest := none }
  sha := List.replicate (callSteps (hashMessage s).bytes.size) none
  shaLength := List.length_replicate
  keccak := fun _ => none
  finish := ⟨none,List.replicate (restoreBlock linked).length none,List.length_replicate,none⟩

inductive HashNativeRun (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage)
    (s : CPU) (schedule : HashSchedule layout ordinary linked s) :
    RegisterMachine → List Access → RegisterMachine → Prop where
  | performed {start beforeDigest afterDigest final : RegisterMachine}
    {child raw : CPU} {footprint : ChildFootprint} {events : List Access}
    (setup : SetupTrace layout ordinary linked s schedule.setup start beforeDigest)
    (digest : DigestTrace layout ordinary linked s schedule child footprint beforeDigest raw events afterDigest)
    (ready : DigestReady linked s child)
    (tail : ReturnedSchedule layout ordinary linked (digestKind (s.reg 13)) s schedule.finish afterDigest final) :
    HashNativeRun layout ordinary linked s schedule start (hashObservations linked s events) final

theorem HashNativeRun.nativeEffects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {s : CPU} {schedule : HashSchedule layout ordinary linked s}
    {start final : RegisterMachine} {events : List Access}
    (run : HashNativeRun layout ordinary linked s schedule start events final) : NativeEffects start final := by
  cases run with
  | performed setup digest _ tail => exact (setup.nativeEffects.trans digest.nativeEffects).trans tail.nativeEffects

theorem HashNativeRun.deterministic {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {s : CPU} {schedule : HashSchedule layout ordinary linked s}
    {start a b : RegisterMachine} {first second : List Access}
    (left : HashNativeRun layout ordinary linked s schedule start first a)
    (right : HashNativeRun layout ordinary linked s schedule start second b) : a = b := by
  cases left with
  | performed setup digest _ exit =>
    cases right with
    | performed setupB digestB _ exitB =>
      cases setup.deterministic setupB
      cases digest.deterministic digestB
      exact exit.deterministic exitB

theorem HashNativeRun.public_events {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {s t : CPU}
    {schedule : HashSchedule layout ordinary linked s} {other : HashSchedule layout ordinary linked t}
    {start startB a b : RegisterMachine} {first second : List Access}
    (same : SameHashPublic s t)
    (left : HashNativeRun layout ordinary linked s schedule start first a)
    (right : HashNativeRun layout ordinary linked t other startB second b) : first = second := by
  cases left with
  | performed _ child ready _ =>
    cases right with
    | performed _ childB readyB _ =>
      exact hash_observations_public same (child.public_events same ready readyB childB)

structure NativeABI (m final : RegisterMachine) (status : Nat) : Prop where
  returnPC : final.regs.get? .PC = readGpr m 1
  stack : readGpr final 2 = readGpr m 2
  saved : ∀ u ∈ saveLocations, u.1 ≠ 0 → readGpr final u.1 = readGpr m u.1
  result : readGpr final 10 = some (BitVec.ofNat 64 status)

theorem native_abi {layout : TranslatedMemory} {s out : CPU} {m final : RegisterMachine} {expected}
    (start : VirtualState layout m s) (exit : VirtualState layout final out)
    (result : HashReturn s out expected) : NativeABI m final expected.1 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [exit.regs.pc,start.regs.gprs,result.returns]
  · rw [exit.regs.gprs,start.regs.gprs,result.sp]
  · intro u present live
    rw [exit.regs.gprs,start.regs.gprs,result.saved u present live]
  · rw [exit.regs.gprs,result.status]

theorem native_hash {layout : TranslatedMemory} {ordinary : Addr → Prop} {placement : Placement}
    {linked : LinkedImage} {s : CPU} {m : RegisterMachine}
    (entry : NativeEntry layout ordinary placement linked s m)
    (schedule : HashSchedule layout ordinary linked s) :
    ∃ final events, HashNativeRun layout ordinary linked s schedule m events final ∧
      NativeABI m final (hashReference s).1 ∧
      physicalDigest layout (s.reg 12) final = (hashReference s).2.map UInt8.toBitVec ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final := by
  obtain ⟨beforeDigest,afterDigest,final,child,raw,footprint,events,setup,digest,ready,finish,view,sys,frame,result,_⟩ :=
    complete_hash_run entry.geometry entry.code entry.executable entry.pc entry.count entry.returnEven
      entry.platform entry.view entry.copy (entry.digest.admit entry.geometry) schedule
  exact ⟨final,hashObservations linked s events,.performed setup digest ready finish,
    native_abi entry.view view result,(physicalDigest_view view entry.outputObserved).trans result.digest,sys,frame⟩

#print axioms native_hash

end Discv5.Hash.RISCV64
