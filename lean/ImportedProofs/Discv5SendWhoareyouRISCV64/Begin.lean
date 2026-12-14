import ImportedProofs.Discv5SendWhoareyouRISCV64.Headers
import ImportedProofs.Discv5SendWhoareyouRISCV64.Children

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure CallerText (binary : Binary) (base : Addr) (initial current : CPU) : Prop where
  loaded : binary.loaded base current
  readonly : ∀ i < byteLength binary.chunks, current.mem.canWrite (base + BitVec.ofNat 64 i) 1 = false
  executable : initial.mem.canExec base (byteLength binary.chunks + 2) = true
  alignment : base.toNat % 4 = 0

theorem CallerText.after {binary : Binary} {base : Addr} {initial s t : CPU}
    (image : CallerText binary base initial s)
    (same : SamePermission s t)
    (bytes : ∀ i < byteLength binary.chunks,
      t.mem.read8 (base + BitVec.ofNat 64 i) = s.mem.read8 (base + BitVec.ofNat 64 i)) :
    CallerText binary base initial t := by
  refine ⟨?_, ?_, image.executable, image.alignment⟩
  · intro i hi
    exact (congrArg UInt8.ofBitVec (bytes i hi)).trans (image.loaded i hi)
  · intro i hi
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm]
    rw [← same]
    exact image.readonly i hi

theorem CallerText.after_call {binary : Binary} {base : Addr} {initial s : CPU}
    (image : CallerText binary base initial s) (call : Callee) :
    CallerText binary base initial (call.enter binary base s) := by
  exact image.after (fun _ => rfl) (fun _ _ => rfl)

theorem CallerText.call_exec {binary : Binary} {base : Addr} {initial s : CPU}
    (image : CallerText binary base initial s) (call : Callee)
    (rights : SamePermission initial s) (pc : s.pc = base + BitVec.ofNat 64 call.site) :
    s.pc.toNat % 2 = 0 ∧ s.mem.canExec s.pc 4 = true ∧ (Access.fetch s.pc 4).permitted s.mem = true := by
  have small : call.site < 2^64 := by cases call <;> decide +kernel
  have even : call.site % 2 = 0 := by cases call <;> decide +kernel
  have atSite : (s.pc - base).toNat = call.site := by
    rw [pc, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have decoded : binary.decode (s.pc - base).toNat = some (call.operation binary) := by
    rw [atSite, call.decoded]
  have exec := (ctr_same_exec rights _ _).trans (Binary.fetch_permission image.executable decoded)
  have addr : s.pc.toNat % 2 = 0 := by
    rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, even]
    have aligned := image.alignment
    omega
  exact ⟨addr, exec, by simp only [Access.permitted, addr, exec, beq_self_eq_true, Bool.and_self]⟩

theorem CallerText.link {binary : Binary} {base : Addr} {initial s : CPU}
    (image : CallerText binary base initial s) (call : Callee)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (pc : s.pc = base + BitVec.ofNat 64 call.site)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ child ast,
      LinkedCall binary base call s layout (applyPeer m peer) child ∧
      ObservedJump layout ordinary initial base call m peer ast child ∧
      SystemRegistersAgree entered child ∧ RAMFrame ordinary entered child := by
  obtain ⟨even, exec, grant⟩ := image.call_exec call rights pc
  exact call.scheduled_link platform view system rights metadata image.loaded pc even exec grant peer

theorem header_with_peers {binary : Binary} {base : Addr} {s initial : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (platform : PeerPlatform layout ordinary entered initial)
    (state : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (image : CallerText binary base initial s) (pc : s.pc = base)
    (stackAligned : (s.reg 2#5 - 112#64).toNat % 8 = 0)
    (scratchAligned : (s.reg 10#5).toNat % 8 = 0)
    (stack : s.mem.canWrite (s.reg 2#5 - 112#64) 112 = true)
    (scratch : s.mem.canWrite (s.reg 10#5) 11168 = true)
    (peers : List (Option (PeerWrite layout ordinary)))
    (ticks : peers.length = (Fragment.header.events s).length) :
    ∃ final asts, let out := Fragment.header.run s
      ObservedPath layout ordinary initial m peers asts final (Fragment.header.events s) ∧ VirtualState layout final out ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ SamePermission initial out ∧
      out.pc = base + BitVec.ofNat 64 Callee.copyHeader.site ∧
      out.reg 2#5 = s.reg 2#5 - 112#64 ∧
      out.reg 10#5 = s.reg 10#5 + 11040#64 ∧
      out.reg 11#5 = s.reg 11#5 + 88#64 ∧
      out.reg 12#5 = 47#64 := by
  have aligned : base.toNat % 2 = 0 := by have a := image.alignment; omega
  have start : s.pc = base + BitVec.ofNat 64 Fragment.header.entryOffset := by
    rw [pc]
    change base = base + 0#64
    rw [BitVec.add_zero]
  obtain ⟨final, asts, ran, live, stable, frame, keepsRights⟩ :=
    Fragment.header.retire_with_peers binary base platform state system rights metadata aligned start
      image.loaded image.readonly image.executable
      (header_data_grants _ stackAligned scratchAligned stack scratch) peers ticks
  obtain ⟨ends, sp, _, _, _, _, a0, a1, a2⟩ := header_arguments s
  refine ⟨final, asts, ran, live, stable, frame, keepsRights, ?_, sp, ?_, a1, a2⟩
  · rw [ends, pc]
    rfl
  · rw [a0, BitVec.add_assoc]
    rfl

end Discv5.SendWhoareyou.RISCV64
