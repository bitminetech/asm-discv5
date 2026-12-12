import ImportedProofs.Discv5MessageDecrypt.RISCV64.VirtualWord

namespace Discv5.MessageDecrypt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority
  WrapperFetchPermission PeerWrite PeerPlatform PeerLocalPath SamePermission NativeEffects
  applyPeer applyPeer_sys applyPeer_frame applyPeer_view frame_widen retireGprEffects)

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def subtractSite : Discv5.LogDistance.RISCV64.Site :=
  Discv5.MsgFinish.RISCV64.scalarSite 50 0x415b0b33
    (.RTYPE (.Regidx 21, .Regidx 22, .Regidx 22, .SUB))

def reduced (s : CPU) : CPU := (s.advance 4).put 22 (s.reg 22 - s.reg 21)

theorem reduced_fields (s : CPU) :
    (reduced s).pc = s.pc + 4#64 ∧ (reduced s).reg 22 = s.reg 22 - s.reg 21 ∧
    (reduced s).reg 18 = s.reg 18 ∧ (reduced s).reg 21 = s.reg 21 ∧
    (reduced s).reg 2 = s.reg 2 ∧ (reduced s).mem = s.mem := by
  simp (config := {decide := true}) [reduced,reg_put]

theorem execute_subtract {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) :
    ∃ out, (retireScalar 4 subtractSite.instr).run m = .ok true out ∧
      VirtualState layout out (reduced s) ∧ out.mem = m.mem ∧
      SystemRegistersAgree m out ∧ NativeEffects m out := by
  let next := setNextPC m (s.advance 4).pc
  have ready := view.regs.next (s.advance 4).pc
  have run : (executeSupported subtractSite.instr).run next =
      .ok (.Retire_Success ()) (writeGpr next 22 (s.reg 22 - s.reg 21)) := by
    change (execute_RTYPE (.Regidx 21) (.Regidx 22) (.Regidx 22) .SUB).run next = _
    have lhs : (rX_bits (.Regidx 22)).run next = .ok (s.reg 22) next :=
      run_readGpr _ _ ready 22
    have rhs : (rX_bits (.Regidx 21)).run next = .ok (s.reg 21) next :=
      run_readGpr _ _ ready 21
    simp only [execute_RTYPE, run_bind, lhs, rhs, run_writeGpr, RETIRE_SUCCESS, run_pure]
    rfl
  obtain ⟨out, ran, registers, memory, system, effects⟩ :=
    retireGprEffects m s view.regs 4 subtractSite.instr 22 (s.reg 22 - s.reg 21) run
  refine ⟨out, ran, ⟨registers, ?_⟩, memory, system, effects⟩
  intro p inside
  rw [memory,(reduced_fields s).2.2.2.2.2]
  exact view.ram p inside

theorem subtract_actual {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    {linked : LinkedImage} {base : Addr}
    (atSub : s.pc = base + 50#64) (loaded : WrapperLoaded linked base s.mem)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (authority : FetchAuthority layout m s) (even : s.pc.toNat % 2 = 0)
    (executable : WrapperFetchPermission s) :
    ∃ out, stepScalar.run m = .ok (some subtractSite.instr) out ∧
      VirtualState layout out (reduced s) ∧ SystemRegistersAgree m out ∧
      RAMFrame layout.owned m out ∧ NativeEffects m out := by
  have member : subtractSite ∈ sites linked := by simp only [sites, List.mem_cons]; tauto
  have fetched := Discv5.Reseed.RISCV64.fetchWrapper view profile authority even executable
  have word := fetchWord member loaded
  change instructionBits s.mem (base + 50#64) = _ at word
  rw [← atSub] at word
  have compressed := run_currentlyEnabled_zca m profile.misa
  have parsed : decodeFetched m (instructionBits s.mem s.pc) =
      some (4, .ok subtractSite.instr m) := by
    rw [word]
    have decodedSub : (encdec_backwards 0x415b0b33#32).run m = .ok subtractSite.instr m :=
      decoded m compressed profile.landing member
    change some (4, (encdec_backwards 0x415b0b33#32).run m) = _
    rw [decodedSub]
  obtain ⟨out,ran,state,mem,system,effects⟩ := execute_subtract view
  exact ⟨out,stepScalar_of_fetch fetched parsed compressed ran,state,system,RAMFrame.same mem,effects⟩

theorem subtract_scheduled {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial s : CPU} (platform : PeerPlatform layout ordinary entered initial)
    {linked : LinkedImage} {base : Addr} (atSub : s.pc = base + 50#64) (loaded : WrapperLoaded linked base s.mem)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (permissions : SamePermission initial s) (ram : RAMFrame ordinary entered m)
    (executable : WrapperFetchPermission s) (even : s.pc.toNat % 2 = 0)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ out, PeerLocalPath layout ordinary m [peer] [subtractSite.instr] out ∧
      VirtualState layout out (reduced s) ∧ SystemRegistersAgree m out ∧
      RAMFrame ordinary m out ∧ NativeEffects (applyPeer m peer) out := by
  have stable := applyPeer_sys m peer
  have frame := applyPeer_frame m peer
  have state := applyPeer_view view peer
  obtain ⟨fetch,_⟩ := platform.ram _ s (system.trans stable) permissions (ram.trans frame) state
  obtain ⟨out,ran,mapped,kept,storage,effects⟩ := subtract_actual atSub loaded state
    (platform.native _ (system.trans stable)) fetch even executable
  exact ⟨out,.cons ran storage (.nil out),mapped,stable.trans kept,
    frame.trans (frame_widen storage platform.ownsOrdinary),effects⟩

end Discv5.MessageDecrypt.RISCV64
