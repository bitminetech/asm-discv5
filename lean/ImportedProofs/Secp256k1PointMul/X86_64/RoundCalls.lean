import ImportedProofs.Secp256k1PointMul.X86_64.Arguments

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1PointDouble (Valid Doubles)
open Secp256k1PointAdd (Adds)

structure ChildReturn {base : Val} (inv : Invocation base) (s t : Cpu)
    (returned : Val) (bytes : Nat) (slot : Local) : Prop where
  pc : t.rip = returned
  live : t.ms = none
  active : t.regs.get .rsp = coreSP inv.cpu
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  memory : ∀ p, ¬(nested inv.cpu bytes).Contains p → ¬(childLink inv.cpu).Contains p →
    ¬(localRegion inv.cpu slot).Contains p → t.mem.read p = s.mem.read p
  reduced : Reduced t.mem (localRegion inv.cpu slot).base
  shared : Shared inv t

structure DoubleTrace {base : Val} (inv : Invocation base) (s t : Cpu) (events : List Event) : Prop where
  path : ∃ (child : Cpu) (ready : DoubleReady inv child) (body : List Event),
    Secp256k1PointDouble.X86_64.SerialEffect (doubleInvocation ready) body t ∧
    events = callFrontEvents doubleArguments doubleJump s ++ body

structure AddTrace {base : Val} (inv : Invocation base) (s t : Cpu) (events : List Event) : Prop where
  path : ∃ (child : Cpu) (ready : AddReady inv child) (body : List Event),
    Secp256k1PointAdd.X86_64.SerialEffect (addInvocation ready) body t ∧
    events = callFrontEvents addArguments addJump s ++ body

set_option maxRecDepth 16000 in
theorem round_double {base : Val} {inv : Invocation base} {s : Cpu} (live : s.ms = none)
    (site : s.rip = base + 0x11e#64) (active : s.regs.get .rsp = coreSP inv.cpu) (shared : Shared inv s)
    (red : Reduced s.mem (localRegion inv.cpu .accumulator).base)
    (good : Valid (pointAt s.mem (localRegion inv.cpu .accumulator).base)) :
    ∃ events t, LinkedReplay (familyAt base) inv.authority s events t ∧ events.length = 3 + Secp256k1PointDouble.X86_64.instructionCount ∧
      ChildReturn inv s t (base + 0x129#64) 400 .accumulator ∧
      Doubles (pointAt s.mem (localRegion inv.cpu .accumulator).base)
        (pointAt t.mem (localRegion inv.cpu .accumulator).base) ∧ DoubleTrace inv s t events := by
  obtain ⟨front, child, entered, count, shape, ready, prep⟩ := prepare_double live site active shared red good
  obtain ⟨body, out, finished, checked⟩ := run_double ready
  have path := entered.append finished
  have math := checked.output.doubles
  change Doubles (pointAt child.mem (child.regs.get .rsi)) (pointAt out.mem (child.regs.get .rdi)) at math
  rw [ready.first, ready.output, prep.localPoint] at math
  have redOut : Reduced out.mem (localRegion inv.cpu .accumulator).base := by
    have x := checked.output.reducedX
    have y := checked.output.reducedY
    have z := checked.output.reducedZ
    change ValueAt out.mem (child.regs.get .rdi) < Secp256k1PointDouble.prime at x
    change ValueAt out.mem (child.regs.get .rdi + 32#64) < Secp256k1PointDouble.prime at y
    change ValueAt out.mem (child.regs.get .rdi + 64#64) < Secp256k1PointDouble.prime at z
    rw [ready.output] at x y z
    exact ⟨x, y, z⟩
  refine ⟨front ++ body, out, path, by rw [List.length_append, count, checked.steps], ?_, math, ⟨child, ready, body, checked, by rw [shape]⟩⟩
  refine ⟨checked.returned.pc.trans ready.continuation, checked.returned.live, ?_,
    fun i => (checked.returned.saved i).trans (prep.saved i), ?_, redOut, shared.progress path⟩
  · rw [checked.returned.stack]
    change child.regs.get .rsp + 8#64 = _
    rw [ready.stack, child_link_base, BitVec.sub_add_cancel]
  · intro p apart link target
    exact (checked.frame p (ready.child_stack ▸ apart) (ready.child_output ▸ target)).trans (prep.memory p link)

set_option maxRecDepth 16000 in
theorem round_add {base : Val} {inv : Invocation base} {s : Cpu} (live : s.ms = none)
    (site : s.rip = base + 0x129#64) (active : s.regs.get .rsp = coreSP inv.cpu) (shared : Shared inv s)
    (red : ∀ i, Reduced s.mem (localRegion inv.cpu (inputSlot i)).base)
    (good : ∀ i, Valid (pointAt s.mem (localRegion inv.cpu (inputSlot i)).base)) :
    ∃ events t, LinkedReplay (familyAt base) inv.authority s events t ∧ events.length = 4 + Secp256k1PointAdd.X86_64.instructionCount ∧
      ChildReturn inv s t (base + 0x13e#64) 560 .candidate ∧
      Adds (pointAt s.mem (localRegion inv.cpu .accumulator).base)
        (pointAt s.mem (localRegion inv.cpu .base).base)
        (pointAt t.mem (localRegion inv.cpu .candidate).base) ∧ AddTrace inv s t events := by
  obtain ⟨front, child, entered, count, shape, ready, prep⟩ := prepare_add live site active shared red good
  obtain ⟨body, out, finished, checked⟩ := run_add ready
  have path := entered.append finished
  have math := checked.output.adds
  change Adds (pointAt child.mem (child.regs.get .rsi)) (pointAt child.mem (child.regs.get .rdx))
    (pointAt out.mem (child.regs.get .rdi)) at math
  rw [show child.regs.get .rsi = (localRegion inv.cpu .accumulator).base from ready.argument .first,
    show child.regs.get .rdx = (localRegion inv.cpu .base).base from ready.argument .second, ready.output,
    prep.localPoint .accumulator, prep.localPoint .base] at math
  have redOut : Reduced out.mem (localRegion inv.cpu .candidate).base := by
    have x := checked.output.reducedX
    have y := checked.output.reducedY
    have z := checked.output.reducedZ
    change ValueAt out.mem (child.regs.get .rdi) < Secp256k1PointDouble.prime at x
    change ValueAt out.mem (child.regs.get .rdi + 32#64) < Secp256k1PointDouble.prime at y
    change ValueAt out.mem (child.regs.get .rdi + 64#64) < Secp256k1PointDouble.prime at z
    rw [ready.output] at x y z
    exact ⟨x, y, z⟩
  refine ⟨front ++ body, out, path, by rw [List.length_append, count, checked.steps], ?_, math, ⟨child, ready, body, checked, by rw [shape]⟩⟩
  refine ⟨checked.returned.pc.trans ready.continuation, checked.returned.live, ?_,
    fun i => (checked.returned.saved i).trans (prep.saved i), ?_, redOut, shared.progress path⟩
  · rw [checked.returned.stack]
    change child.regs.get .rsp + 8#64 = _
    rw [ready.stack, child_link_base, BitVec.sub_add_cancel]
  · intro p apart link target
    exact (checked.frame p (ready.child_stack ▸ apart) (ready.child_output ▸ target)).trans (prep.memory p link)

end Discv5.Imported.Secp256k1PointMul.X86_64
