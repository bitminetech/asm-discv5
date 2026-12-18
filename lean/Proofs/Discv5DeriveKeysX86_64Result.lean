import Proofs.Discv5DeriveKeysX86_64Scope
import Proofs.Discv5DeriveKeysX86_64ClosingPublic

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.X86_64 (savedReg platformState byteView byteView_read)
open AES128GHASH.RV64 (octets)

variable {layout : LinkLayout}

structure Result (layout : LinkLayout) (s out : Cpu) : Prop where
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : platformState out = platformState s
  code : out.regs.get .rax = BitVec.ofNat 64 (status (reference (inputs s)))
  shared : ∀ p, (scope layout s).shared p → out.mem.read p = s.mem.read p
  failure : reference (inputs s) = none →
    ∀ p, (buffers s).output.Contains p → out.mem.read p = s.mem.read p
  success : ∀ data, (reference (inputs s)).map encode = some data →
    octets (byteView out.mem) (buffers s).keys 32 = data.data.toList

set_option maxHeartbeats 1200000 in
theorem Invocation.realize (c : Invocation layout) {t : Cpu} (m : Sequence c.entry.toResources t)
    (env : c.Environment) (tick : Nat) :
    ∃ out, c.Scheduled env tick m.events out ∧ Result layout c.cpu out ∧
      ∀ e ∈ m.events, CallAccess (scope layout c.cpu) (InstructionObservation.access e) := by
  have path := m.safe (w := c.entry) c.rights
  have done := m.completed
  obtain ⟨mem, ran, cells⟩ := path.schedule env tick _ (fun _ _ => rfl)
  have dest (p) (hit : (buffers c.cpu).output.Contains p) : mem.read p = t.mem.read p :=
    cells p (.inr (.inr hit))
  refine ⟨{t with mem := mem}, ⟨ran, done.pc⟩, ⟨done.live, done.stack, done.registers,
    path.platform, done.outcome.result, ?_, ?_, ?_⟩, path.accesses⟩
  · intro p shared
    exact (cells _ (.inl shared)).trans (read8_of_cell _ (done.outcome.outside p
      (fun inside => c.apart p shared (.inl inside)) (fun _ hit => c.apart p shared (.inr hit))))
  · intro failure p hit
    have code : t.regs.get .rax = 2#64 := by
      have eq : t.regs.get .rax = BitVec.ofNat 64 (status (reference (inputs c.cpu))) :=
        done.outcome.result
      rw [failure] at eq
      exact eq
    apply (dest p hit).trans
    exact read8_of_cell _ (done.outcome.outside p
      (fun inside => c.entry.geometry.buffersValid.distinct p ⟨inside, hit⟩)
      (fun zero _ => (by decide : (2#64 : Val) ≠ 0) (code.symm.trans zero)))
  · intro data success
    apply Eq.trans _ (done.outcome.bytes data success)
    unfold octets
    apply List.map_congr_left
    intro j present
    have hit := caller_region_contains_offset _ c.entry.geometry.buffersValid.keys j
      (List.mem_range.mp present)
    exact congrArg UInt8.ofBitVec (dest _ hit)

end Discv5.DeriveKeys.X86_64
