import ImportedProofs.Discv5ChallengeNew.RISCV64.WrapperGrants

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerWrite SamePermission
  NativeEffects applyPeer applyPeer_sys applyPeer_frame applyPeer_view frame_widen fetchGranules)

theorem direct_scheduled {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m entry : RegisterMachine} {initial s : CPU}
    (platform : PeerPlatform layout ordinary entry initial) (view : VirtualState layout m s)
    (system : SystemRegistersAgree entry m) (perms : SamePermission initial s)
    (frame : RAMFrame ordinary entry m) (linked : LinkedImage) (edgeIndex : Fin 8)
    (atSite : s.pc = callPC linked edgeIndex) (loaded : WrapperLoaded (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 220 = true)
    {stop : Addr} (running : s.pc ≠ stop)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ out, ScopedPrefix layout ordinary stop m [peer] [(edge edgeIndex).instr] out ∧
      VirtualState layout out (enteredState linked edgeIndex s) ∧
      SystemRegistersAgree m out ∧ RAMFrame ordinary m out ∧ NativeEffects m out := by
  let affected := applyPeer m peer
  have changed := applyPeer_frame m peer
  have stable := applyPeer_sys m peer
  have ready := system.trans stable
  have projection := applyPeer_view view peer
  obtain ⟨fetch, _⟩ := platform.ram affected s ready perms (frame.trans changed) projection
  obtain ⟨fit, aligned⟩ := code_geometry linked
  obtain ⟨even, canFetch⟩ := localFetchPermissions (member edgeIndex) atSite fit aligned loaded executable
  obtain ⟨out, retired, enters, unchanged, _, child, effects⟩ :=
    enter_actual_child linked edgeIndex atSite loaded projection
      (platform.native _ ready) fetch canFetch even
  have live : m.regs.get? .PC ≠ some stop := by
    rw [view.regs.pc]
    exact fun ended => running (Option.some.inj ended)
  exact ⟨out, .retire live retired child (.done _), enters, stable.trans unchanged,
    changed.trans (frame_widen child platform.ownsOrdinary), (peer_native_effects m peer).trans effects⟩

theorem entered_arguments (linked : LinkedImage) (i : Fin 8) (s : CPU) :
    (enteredState linked i s).pc = destination (wrappedAddress linked) i ∧
    (enteredState linked i s).reg 1 = resumePC linked i ∧
    (∀ r : Reg, r ≠ 0 → r ≠ 1 → (enteredState linked i s).reg r = s.reg r) ∧
    (enteredState linked i s).mem = s.mem := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · change (s.put 1 (resumePC linked i)).reg 1 = _
    simp (config := {decide := true}) only [reg_put, if_true, if_false]
  · intro r live distinct
    change (s.put 1 (resumePC linked i)).reg r = _
    rw [reg_put, if_neg live, if_neg distinct]

end Discv5.ChallengeNew.RISCV64
