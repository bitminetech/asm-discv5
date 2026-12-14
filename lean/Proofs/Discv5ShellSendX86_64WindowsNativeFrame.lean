import Proofs.Discv5ShellSendX86_64WindowsRequest

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellSend.X86_64.Linux (actionRegion)
open Discv5.ShellSockaddr.X86_64 (shift_span)

theorem native_return_slot {name : Import} {api g table socket act s v}
    (entry : ScopedEntry api g table socket act s)
    (sp : v.regs.rsp = s.regs.rsp - 240)
    (pc : v.mem.readSize .q v.regs.rsp = returnPC s.rip name) :
    NativeFrame g v := by
  have inStack : frame s.regs.rsp ∈ inputRegions s act ++
      [frame s.regs.rsp] := by simp
  have target : (Site.wrapper ⟨if name = .sendto then 31 else 34, by split <;> decide⟩).address s.rip =
      returnPC s.rip name := by
    cases name <;> simp [Site.address, returnPC, callOffset, windowsOffsets, BitVec.add_assoc]
  let site := Site.wrapper ⟨if name = .sendto then 31 else 34, by split <;> decide⟩
  have byte := entry.site_byte site 0 site.positive
  have execute := entry.codeGrant (wrapperCode s.rip) (by simp [textRegions]) _
    (by simpa only [BitVec.add_zero] using byte)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sp, BitVec.toNat_sub_of_le entry.stackRoom]
    have room := entry.stackRoom
    have aligned := entry.stackAligned
    change (s.regs.rsp.toNat - 240) % 16 = 8
    omega
  · intro i fit
    rw [sp]
    apply entry.readGrant _ inStack
    simpa only [BitVec.add_zero] using stack_span entry (n := 240) (off := 0) (i := i) (by decide) (by omega)
  · intro i hi
    rw [sp]
    exact entry.writeGrant _ (.inl (stack_span entry (n := 240) (off := 8) (i := i)
      (by decide) (by omega)))
  · rw [sp]
    apply (entry.readGrant _ inStack _ _).2
    simpa only [BitVec.add_zero] using stack_span entry (n := 240) (off := 0) (i := 8) (by decide) (by decide)
  · rw [pc, ← target]
    exact execute.1
  · rw [pc, ← target]
    exact execute.2

theorem send_permitted {api g table socket endpoint payload initial t}
    (entry : ScopedEntry api g table socket (.send endpoint payload) initial)
    (sp : t.regs.rsp = initial.regs.rsp - 240)
    (pc : t.mem.readSize .q t.regs.rsp = returnPC initial.rip .sendto)
    (args : arguments t = issuedArguments initial socket endpoint payload) :
    SendPermitted g t := by
  unfold SendPermitted
  rw [args]
  refine ⟨native_return_slot entry sp pc, ?_, rfl, ?_, ?_⟩
  · intro i fit
    rw [sp]
    exact entry.readGrant (frame initial.regs.rsp) (by simp) _
      (stack_span entry (n := 240) (off := 40) (i := i) (by decide) (by omega))
  · intro i fit
    change i < (BitVec.ofNat 32 (datagramLayout socket endpoint).length).toNat at fit
    have bound := sockaddr_length_cases socket endpoint
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at fit
    exact entry.readGrant (frame initial.regs.rsp) (by simp) _
      (stack_span entry (n := 232) (off := 48) (i := i) (by decide) (by omega))
  · intro i fit
    change i < (BitVec.ofNat 32 payload.length).toNat at fit
    have bound := entry.checkedAction.2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at fit
    have valid : (actionRegion initial (.send endpoint payload)).Valid :=
      entry.dataValid _ (by simp [inputRegions])
    exact entry.readGrant _ (by simp [inputRegions]) _
      (shift_span valid (off := 56) (width := payload.length) (Nat.le_refl _) i fit)

end Discv5.ShellSend.X86_64.Windows
