import ImportedProofs.Secp256k1Sign.RecordStraightRISCV64

namespace Discv5.RecordBuild.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (TranslatedMemory SamePermission VirtualState PeerPlatform PeerWrite
  PeerLocalPath NativeEffects applyPeer)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 25000
set_option maxHeartbeats 1250000

theorem LogicalLocalPath.keeps {linked : LinkLayout} {s t : CPU} {block : List Site}
    (path : LogicalLocalPath linked (linkedAddress linked) s block t)
    (loader : CallerCode linked s) : CallerCode linked t ∧ SamePermission s t := by
  induction path with
  | nil => exact ⟨loader, fun _ => rfl⟩
  | @cons s t site rest op first tail ih =>
    obtain ⟨next, perm⟩ := ih (loader.after first)
    exact ⟨next, fun p => (op.permissions s p).symm.trans (perm p)⟩

theorem CallerCode.call {linked : LinkLayout} {s : CPU} (loader : CallerCode linked s)
    {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial : CPU}
    (e : Edge) (platform : PeerPlatform layout ordinary entered initial)
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 (callSite linked e).offset)
    (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (ram : RAMFrame ordinary entered m) (peer : Option (PeerWrite layout ordinary)) :
    ∃ out, PeerLocalPath layout ordinary m [peer] [(callSite linked e).instr] out ∧
      VirtualState layout out (entryState e linked (linkedAddress linked) s) ∧
      SystemRegistersAgree m out ∧ RAMFrame ordinary m out ∧ NativeEffects (applyPeer m peer) out ∧
      (∀ a ∈ fetches e linked (linkedAddress linked), a.Within layout.observed) := by
  obtain ⟨even, exec, bits⟩ := loader.instructions _ (member e linked)
  have same : ({s with pc := linkedAddress linked + BitVec.ofNat 64 (callSite linked e).offset} : CPU) = s := by
    rw [← pc]
  have aligned : Sail.BitVec.access (linkedAddress linked + relative linked e) 0 = 0#1 := by
    cases linked <;> cases e <;> decide +kernel
  exact scheduled e linked _ platform pc (by rw [pc]; exact bits) view system permissions ram
    (same ▸ exec) (pc ▸ even) aligned peer

def sequenceCPU (linked : LinkLayout) (s : CPU) : CPU :=
  entryState .sequence linked (linkedAddress linked) (openedState s)

theorem call_keeps_permissions (linked : LinkLayout) (e : Edge) (s t : CPU)
    (perm : SamePermission s t) : SamePermission s (entryState e linked (linkedAddress linked) t) := by
  intro p
  change s.mem.perm p = t.mem.perm p
  exact perm p

attribute [local irreducible] openedState entryPrefix in
theorem begin_sequence {linked : LinkLayout} {s : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered : RegisterMachine}
    (platform : PeerPlatform layout ordinary entered s) (view : VirtualState layout entered s)
    (loader : CallerCode linked s) (pc : s.pc = linkedAddress linked)
    (stack : ∀ i < 13, (Access.write (frameSP s + BitVec.ofNat 64 (i * 8)) .double).permitted s.mem = true)
    (seqRead : (Access.read (s.reg 10 + 104) .double).permitted s.mem = true)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = (entryPrefix linked).length)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ mid out, ScheduledLocal layout ordinary linked (linkedAddress linked) entered peers (entryPrefix linked)
        (wrapperObservations s (entryPrefix linked)) mid ∧
      PeerLocalPath layout ordinary mid [peer] [(callSite linked .sequence).instr] out ∧
      VirtualState layout out (sequenceCPU linked s) ∧
      SystemRegistersAgree entered out ∧ RAMFrame ordinary entered out ∧
      NativeEffects entered out ∧ SamePermission s (sequenceCPU linked s) := by
  have path := entry_loaded loader pc stack seqRead
  obtain ⟨code, perms⟩ := path.keeps loader
  obtain ⟨mid, ran, projected, sys, frame⟩ := path.scheduled platform view
    (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) peers ticks
  have ready : (openedState s).pc = linkedAddress linked + BitVec.ofNat 64 (callSite linked .sequence).offset := by
    rw [(entry_effect s).pc, pc]
    rfl
  obtain ⟨out, call, state, stable, kept, effects, _⟩ :=
    code.call .sequence platform ready projected sys perms frame peer
  exact ⟨mid, out, ran, call, state, sys.trans stable, frame.trans kept,
    ran.nativeEffects.trans ((Discv5.Reseed.RISCV64.applyPeer_effects _ _).trans effects),
    call_keeps_permissions linked .sequence s (openedState s) perms⟩

end Discv5.RecordBuild.RISCV64
