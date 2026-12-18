import Proofs.Discv5DeriveKeysARM64Scope

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State Reg)
open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open AES128GHASH.RV64 (octets)

variable {layout : LinkLayout}

structure Result (layout : LinkLayout) (s out : State) : Prop where
  live : out.status = .Running
  stack : out.sp = s.sp
  registers : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : SystemFrame s out
  code : out.readReg64 .x0 = BitVec.ofNat 64 (status (reference (inputs s)))
  shared : ∀ p, (scope layout s).shared p → out.mem.cells p = s.mem.cells p
  failure : reference (inputs s) = none →
    ∀ p, (buffers s).output.Contains p → out.mem.cells p = s.mem.cells p
  success : ∀ data, (reference (inputs s)).map encode = some data →
    octets out.mem (buffers s).keys 32 = data.data.toList

set_option maxHeartbeats 1200000 in
theorem Invocation.realize (c : Invocation layout) {t : State} (m : Sequence c.entry t)
    (env : c.Environment) (tick : Nat) :
    ∃ out, c.Scheduled env tick m.events out ∧ Result layout c.cpu out ∧
      ∀ e ∈ m.events, CallAccess (scope layout c.cpu) (observedAccessEvent e) := by
  have path := m.native c.code
  have done := m.completed
  have access := path.borrowed done.live c.rights
  obtain ⟨out, ran, cpu, cells⟩ := path.scheduled done.live access env tick _ rfl (fun _ _ => rfl)
  have read (r : Reg) : t.readReg64 r = out.readReg64 r := congrArg (·.readReg64 r) cpu
  have dest (p) (hit : (buffers c.cpu).output.Contains p) : out.mem.cells p = t.mem.cells p :=
    (cells p (.inr (.inr hit))).symm
  have platform : SystemFrame c.cpu out := by
    obtain ⟨gpr, vec, flags, tls⟩ := m.platform c.text
    have vectors : t.vregs = out.vregs := by have eq := congrArg State.vregs cpu; exact eq
    have fpsr : t.fpsr = out.fpsr := by have eq := congrArg State.fpsr cpu; exact eq
    have thread : t.tpidrEl0 = out.tpidrEl0 := by have eq := congrArg State.tpidrEl0 cpu; exact eq
    exact ⟨fun r keep => (read (.gpr r)).symm.trans (gpr r keep),
      vectors.symm.trans vec, fpsr.symm.trans flags, thread.symm.trans tls⟩
  refine ⟨out, ⟨ran, (congrArg State.pc cpu).symm.trans done.pc, path.before c.code.external⟩,
    ⟨(congrArg State.status cpu).symm.trans done.live, (congrArg State.sp cpu).symm.trans done.stack,
      fun i => (read _).symm.trans (done.registers i), platform,
      (read .x0).symm.trans done.outcome.result, ?_, ?_, ?_⟩, access⟩
  · intro p shared
    exact (cells _ (.inl shared)).symm.trans (done.outcome.outside p
      (fun inside => c.apart p shared (.inl inside)) (fun _ hit => c.apart p shared (.inr hit)))
  · intro failure p hit
    have code : t.readReg64 .x0 = 2#64 := by
      have eq : t.readReg64 .x0 = BitVec.ofNat 64 (status (reference (inputs c.cpu))) :=
        done.outcome.result
      rw [failure] at eq
      exact eq
    apply (dest p hit).trans
    exact done.outcome.outside p
      (fun inside => c.entry.geometry.buffersValid.distinct p ⟨inside, hit⟩)
      (fun zero => by rw [code] at zero; contradiction)
  · intro data success
    apply Eq.trans _ (done.outcome.bytes data success)
    unfold octets
    apply List.map_congr_left
    intro j present
    have hit := caller_region_contains_offset _ c.entry.geometry.buffersValid.keys j
      (List.mem_range.mp present)
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (dest _ hit))

end Discv5.DeriveKeys.ARM64
