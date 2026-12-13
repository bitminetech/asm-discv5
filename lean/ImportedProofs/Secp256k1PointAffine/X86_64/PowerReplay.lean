import ImportedProofs.Secp256k1PointAffine.X86_64.PowerAdmission
import Proofs.P256ModPow.X86CallPath

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X86_64 (DataByte)
open Crypto.P256.ModPow.X86_64 (Invocation)

theorem power_replay {base : Val} {cpu : Cpu} {a : Authority}
    (h : PowerAdmission (powBase base) cpu a) :
    LinkedReplay (familyAt base) a cpu h.invocation.trace h.invocation.returned :=
  lift_child h.invocation.execution (restrict_authority_within _ _)

theorem enter_power_replay {s : Cpu} {a : Authority}
    (live : s.ms = none) (code : loaded instructions s.rip s)
    (rights : CodeAuthority instructions s.rip a) (data : DataGrants a entry s)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 128#64, 8⟩ p →
      canonical p = true ∧ a.writable p) :
    LinkedReplay (familyAt s.rip) a s
      (publicEvents entry s ++ [((entryState s).rip, powerCall, [⟨true, s.regs.get .rsp - 128#64, 8⟩])])
      (powerEntry s) := by
  have entered := entry_effect s live
  have prefixRun := fragment_replay (off := 0) entry_checked (by simp) code rights data entered.live
  have callPC : (entryState s).rip = s.rip + BitVec.ofNat 64 0x50 := entered.atCall
  have address : (entryState s).regs.get .rsp - 8#64 = s.regs.get .rsp - 128#64 := by
    rw [entered.stack, BitVec.sub_sub]
    rfl
  have slot' : ∀ p, DataByte ⟨true, (entryState s).regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ a.writable p := by
    rw [address]
    exact slot
  have after := prefixRun.keeps_code rights code
  have call := call_replay callPC after rights entered.live (by decide) (by decide) call_sites.1 slot'
  rw [address] at call
  exact prefixRun.append call

end Discv5.Imported.Secp256k1PointAffine.X86_64
