import ImportedProofs.Secp256k1Verify.X86_64.PowerBound
import ImportedProofs.Secp256k1Verify.X86_64.PowerGeometry
import ImportedProofs.Secp256k1LiftX.X86_64.CallReplay
import Proofs.P256ModPow.X86Result

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModPow (encodeMont referenceValue)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (initialModulus initialInverse initialBase initialOne initialExp returnSlot Invocation)
open Discv5.Imported.Secp256k1LiftX.X86_64 (replay_candidate)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

def PowerTrace (s u : Cpu) (events : List Event) : Prop :=
  ∃ child : Invocation (powerBase s), child.cpu = inverseSite.calledState u ∧
    (inverseSite.calledState u).mem.readSize .q (returnSlot (inverseSite.calledState u)).base =
      s.rip + 0x2b6#64 ∧ events = inverseSite.trace u ++ child.trace

theorem Entry.power_child {s u : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (past : LinkedReplay (fullFamily s.rip) a s pre u)
    (pc : u.rip = s.rip + BitVec.ofNat 64 inverseSite.argumentOffset) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64) (orderPtr : u.regs.get .r15 = s.rip + 0x1830#64)
    (modulo : Modulus (initialModulus (inverseSite.calledState u)) (initialInverse (inverseSite.calledState u)))
    (reduced : initialBase (inverseSite.calledState u) < initialModulus (inverseSite.calledState u))
    (one : initialOne (inverseSite.calledState u) = encodeMont (initialModulus (inverseSite.calledState u)) 1) :
    ∃ out events, LinkedReplay (fullFamily s.rip) a u events out ∧
      out.rip = s.rip + 0x2b6#64 ∧ out.regs.get .rsp = u.regs.get .rsp ∧
      out.ms = none ∧ events.length ≤ (inverseSite.trace u).length + Crypto.P256.ModPow.X86_64.stepBound ∧
      (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) =
        (inverseSite.calledState u).regs.get (Crypto.X86_64.savedReg i)) ∧
      (readLimbs out.mem ((inverseSite.calledState u).regs.get .rdi)).value =
        referenceValue (initialModulus (inverseSite.calledState u))
          (initialBase (inverseSite.calledState u)) (initialExp (inverseSite.calledState u)) ∧
      (∀ p, ¬ (Crypto.P256.ModPow.X86_64.stack (inverseSite.calledState u)).Contains p →
        ¬ (Crypto.P256.ModPow.X86_64.destination (inverseSite.calledState u)).Contains p →
        out.mem.read p = (inverseSite.calledState u).mem.read p) ∧ PowerTrace s u events := by
  let root := h.executable .verify
  obtain ⟨entry, prepared, loc, regs, mem, ok⟩ :=
    h.linked_child_entry inverseSite pc live sp (past.keeps_code root (h.code .verify))
  have addr : powerBase s = s.rip + 0x1250#64 := by
    change s.rip + 0x470#64 + 0xde0#64 = _
    rw [BitVec.add_assoc]
    rfl
  have start : (inverseSite.calledState u).rip = powerBase s := loc.trans addr.symm
  have childSP : (inverseSite.calledState u).regs.get .rsp = u.regs.get .rsp - 8#64 := by
    rw [regs, Regs.get_set_same]
  have callerSP : (inverseSite.calledState u).regs.get .rsp = s.regs.get .rsp - 896#64 := by
    rw [childSP, sp, BitVec.sub_sub]
    rfl
  have link : (inverseSite.calledState u).mem.readSize .q ((inverseSite.calledState u).regs.get .rsp) =
      s.rip + 0x2b6#64 := by
    rw [childSP, mem, read64_write64]
    rfl
  let resources := h.power_admission (past.append (widen_replay entry))
    (inverse_geometry sp orderPtr prepared regs) callerSP start ok link modulo reduced one
  let c := resources.invocation
  have native := replay_candidate (base := s.rip + 0x470#64) resources
  refine ⟨c.returned, inverseSite.trace u ++ c.trace, (widen_replay entry).append (widen_replay (lift_replay native)),
    ?_, ?_, c.returns.live, ?_, c.final_saved, ?_, c.final_frame, ⟨c,rfl,link,rfl⟩⟩
  · rw [c.final_pc]
    change (inverseSite.calledState u).mem.readSize .q ((inverseSite.calledState u).regs.get .rsp) = _
    exact link
  · rw [c.final_stack]
    change (inverseSite.calledState u).regs.get .rsp + 8#64 = u.regs.get .rsp
    rw [childSP, BitVec.sub_add_cancel]
  · rw [List.length_append]
    exact Nat.add_le_add_left c.verify_trace_bound _
  · have bytes := congrArg ofLE (c.final_bytes (fun _ _ => rfl))
    have M : initialModulus c.cpu < 256 ^ 32 := (readLimbs _ _).value_lt
    have A : initialBase c.cpu < 256 ^ 32 := (readLimbs _ _).value_lt
    have E : initialExp c.cpu < 256 ^ 32 := (readLimbs _ _).value_lt
    have result : (readLimbs c.returned.mem (Crypto.P256.ModPow.X86_64.destination c.cpu).base).value < 256 ^ 32 :=
      (readLimbs _ _).value_lt
    have value : referenceValue (initialModulus c.cpu) (initialBase c.cpu) (initialExp c.cpu) < 256 ^ 32 :=
      (Nat.mod_lt _ c.modulo.positive).trans M
    simpa only [Crypto.P256.ModPow.X86_64.Invocation.expected,
      Crypto.P256.ModPow.referenceBytes, ofLE_toLE, Nat.mod_eq_of_lt M, Nat.mod_eq_of_lt A,
      Nat.mod_eq_of_lt E, Nat.mod_eq_of_lt result, Nat.mod_eq_of_lt value] using bytes

end Discv5.Imported.Secp256k1Verify.X86_64
