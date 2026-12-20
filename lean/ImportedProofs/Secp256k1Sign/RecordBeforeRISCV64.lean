import ImportedProofs.Secp256k1Sign.RecordContentEntryRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

open Discv5.Reseed.RISCV64 (PeerLocalPath NativeEffects)
open Discv5.RLPUInt.RISCV64 (textRegion LinuxBoundary)
variable {sk : Vector UInt8 32}

structure BeforeAssets (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (s : CPU) (entered : RegisterMachine) : Prop where
  helpers : HelperPlatform layout p l (statePtr s) (workPtr s) s entered
  start : Ready layout p l s entered s entered
  pc : s.pc = linkedAddress l
  stack : ∀ i < 13, (Access.write (frameSP s + BitVec.ofNat 64 (i * 8)) .double).permitted s.mem = true
  seqRead : (Access.read (s.reg 10 + 104) .double).permitted s.mem = true
  apart : ∀ j < 2096, ∀ i < 104, statePtr s + BitVec.ofNat 64 j ≠ frameSP s + BitVec.ofNat 64 i
  offCode : ∀ q, (s.mem.perm q).x = true ∨ (RLPBytes.RISCV64.textRegion (bytePC l)).Contains q →
    ∀ i < 104, q ≠ frameSP s + BitVec.ofNat 64 i
  space : (frameSP s).toNat + 2224 ≤ 2^64
  seen : ∀ q, (textRegion (sequenceBase l)).Contains q → layout.observed q
  exec : ∀ q, (textRegion (sequenceBase l)).Contains q → (s.mem.perm q).x = true
  image : ∀ i < RLPUInt.Image.riscv64Bytes.length,
    s.mem.read8 (sequenceBase l + BitVec.ofNat 64 i) = RLPUInt.Image.riscv64Bytes[i]!
  resume : p.executable (sequenceResume l)
  native : ∀ m, SystemRegistersAgree entered m → RAMFrame p.ordinary entered m →
    LinuxBoundary (storeLayout p) m (textRegion (sequenceBase l)) ⟨workPtr s,2112⟩
  restore : RestoreGrant s

theorem BeforeAssets.separate (a : BeforeAssets layout p l s entered) (q : Addr) (saved : savedAt s q) :
    ¬Copy.ARM64.Within (statePtr s + 184) 308 q := by
  obtain ⟨i,hi,rfl⟩ := saved
  rintro ⟨j,hj,atState⟩
  have h := a.apart (184+j) (by omega) i hi
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
  exact h atState.symm

theorem BeforeAssets.seed (a : BeforeAssets layout p l s entered)
    (first : Started layout p l x sk s entered m) :
    SeedGrant layout p l (statePtr s) (workPtr s) m := by
  refine ⟨a.helpers.os.toSpace,?_,a.resume,a.native m first.ready.sys first.ready.ram,a.seen⟩
  intro i hi
  let q := sequenceBase l + BitVec.ofNat 64 i
  have bound : RLPUInt.Image.riscv64Bytes.length ≤ 76 := by decide +kernel
  have hit : (textRegion (sequenceBase l)).Contains q :=
    offset_in (sequence_geometry l).1 (Nat.lt_of_lt_of_le hi bound)
  change (m.mem[(p.physical q).toNat]?).getD 0 = _
  rw [a.helpers.os.mapping,first.ready.view.ram q (a.seen q hit)]
  have direct (a : CPU) : (entryState .sequence l (linkedAddress l) a).mem = a.mem := by
    simp (config := {decide := true}) [entryState,CPU.put]
  rw [sequenceCPU,direct]
  exact (saved_frame_keeps s q (a.offCode q (.inl (a.exec q hit)))).trans (a.image i hi)

def sequenceTick (l : LinkLayout) (tick : Nat) := tick + (entryPrefix l).length + 1

def contentTick (l : LinkLayout) (tick : Nat) (trace : List RLPUInt.RISCV64.Access)
    (history : List RoundEvents) := sequenceTick l tick + trace.length + 1 + roundTicks history + 2 + 5

structure Prefix (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (x : Input) (sk : Vector UInt8 32) (s : CPU) (entered : RegisterMachine)
    (plan : Policy layout p) (tick : Nat) (m : RegisterMachine) (v : CPU) (z : RegisterMachine)
    (trace : List RLPUInt.RISCV64.Access) (history : List RoundEvents) : Prop where
  entry : ∃ mid, ScheduledLocal layout p.ordinary l (linkedAddress l) entered
      (window plan tick (entryPrefix l)) (entryPrefix l) (wrapperObservations s (entryPrefix l)) mid ∧
    PeerLocalPath layout p.ordinary mid [plan (tick+(entryPrefix l).length)] [(callSite l .sequence).instr] m
  effects : NativeEffects entered m
  run : PayloadRun layout p l x sk s entered m plan (sequenceTick l tick) v z trace history

theorem BeforeAssets.payload (a : BeforeAssets layout p l s entered)
    (data : StateInput s.mem (statePtr s) x sk) (plan : Policy layout p) (tick : Nat) :
    ∃ m v z trace history, Prefix layout p l x sk s entered plan tick m v z trace history := by
  obtain ⟨mid,m,ran,call,eff,first⟩ := start_record a.helpers.os data a.start a.pc a.stack a.seqRead
    a.apart a.offCode plan tick
  obtain ⟨v,z,trace,history,run⟩ := first.run_payload (a.seed first) a.helpers.os a.helpers.seen
    a.space plan (sequenceTick l tick)
  exact ⟨m,v,z,trace,history,⟨mid,ran,call⟩,eff,run⟩

end Discv5.RecordBuild.RISCV64
