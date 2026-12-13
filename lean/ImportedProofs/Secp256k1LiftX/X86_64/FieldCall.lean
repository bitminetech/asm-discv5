import ImportedProofs.Secp256k1LiftX.X86_64.FieldGeometry
import ImportedProofs.Secp256k1LiftX.X86_64.WrapperCalls

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.PointLoad.X86_64 (FieldEffect fieldRun fieldCode fieldRead leafTrace mul_field_effect mul_inputs)

theorem Called.link {site : CallSite} {base : Val} {s t : Cpu} (h : Called site base s t) :
    t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (site.callOffset + 5) := by
  rw [h.stack, h.memory, read64_write64]

theorem Called.link_canonical {site : CallSite} {s t u : Cpu} {a : Authority}
    (h : Invocation s a) (called : Called site s.rip t u) :
    canonical (u.mem.readSize .q (u.regs.get .rsp)) = true := by
  rw [called.link]
  exact h.near _ (by change site.callOffset + 5 < 0x14e8; cases site <;> decide)

theorem FieldEffect.body {op : FieldOp} {site : CallSite} {s t u out : Cpu} {words}
    (ctx : BodyContext s t) (called : Called site s.rip t u) (returned : FieldEffect op u out words) :
    out.rip = s.rip + BitVec.ofNat 64 (site.callOffset + 5) ∧ BodyContext s out := by
  refine ⟨returned.pc.trans called.link, returned.live, ?_,
    returned.output.trans (called.output.trans ctx.output),
    returned.input.trans (called.input.trans ctx.input),
    returned.constants.trans (called.table.trans ctx.table)⟩
  rw [returned.stack, called.stack, BitVec.sub_add_cancel, ctx.stack]

theorem Invocation.multiply_child {s t : Cpu} {a : Authority} {trace} (h : Invocation s a)
    (site : CallSite) (target : site.targetOffset = Routine.multiply.offset) (ctx : BodyContext s t)
    (pc : t.rip = s.rip + BitVec.ofNat 64 site.startOffset)
    (past : LinkedReplay (family s.rip) a s trace t)
    (table : Modulus (fieldRead (site.enter t) .rcx).value
      ((site.enter t).mem.readSize .q ((site.enter t).regs.get .rcx + 32#64)).toNat)
    (right : (fieldRead (site.enter t) .rdx).value < (fieldRead (site.enter t) .rcx).value) :
    ∃ events words, LinkedReplay (family s.rip) a t events (fieldRun .mul (site.enter t)) ∧
      FieldEffect .mul (site.enter t) (fieldRun .mul (site.enter t)) words ∧
      (fieldRun .mul (site.enter t)).rip = s.rip + BitVec.ofNat 64 (site.callOffset + 5) ∧
      BodyContext s (fieldRun .mul (site.enter t)) := by
  obtain ⟨called, _, path⟩ := h.linked_call site ctx pc past
  let u := site.enter t
  have w := h.field_windows ctx pc called
  have footprints := h.mul_footprints ctx pc called
  have ⟨words, result⟩ := mul_field_effect u footprints called.live (called.link_canonical h) table right
  have input := mul_inputs u footprints called.live table right
  have data := w.grants .mul (fun _ => input) result.live
  have entry : u.rip = (family s.rip).address .multiply := by
    rw [called.pc, target]
    rfl
  have image := (past.append path).keeps_code (h.executable .multiply) (h.code .multiply)
  have code := h.executable .multiply
  have body := field_replay .mul entry image ⟨code.code, code.separate⟩ data result.live
  exact ⟨_, words, path.append body, result, FieldEffect.body ctx called result⟩

end Discv5.Imported.Secp256k1LiftX.X86_64
