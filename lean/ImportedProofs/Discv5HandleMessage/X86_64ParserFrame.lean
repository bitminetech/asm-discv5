import ImportedProofs.Discv5HandleMessage.X86_64FramePath

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 360000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open PacketEncode.X86_64 (fixedRegs)
variable {code : Address → Prop} {d : SendMessage.Input} {t u : Cpu}
  {pl : Rlp.Baseline.Placement} {base : Address} {dest : Address}

private theorem rdi_stack (s : Cpu) (v pc : Address) :
    (movePC s .rdi v pc).regs.rsp = s.regs.rsp := rfl

private theorem rsi_stack (s : Cpu) (v pc : Address) :
    (movePC s .rsi v pc).regs.rsp = s.regs.rsp := rfl

private theorem link_at_decoder (s : Cpu) (base dest : Address) (away : LinkFree code s) :
    Shield code (byteView s.mem) (byteView (decodeCall base dest s).mem) :=
  link_shield s.mem _ (sitePC base 27) away

private theorem shield_items {m n : Mem} (v : l.Valid d)
    (free : ∀ q, code q → ¬l.scratch.Contains q)
    (cover : ∀ q, code q → ¬pl.stack.Contains q)
    (kept : ∀ q, ¬pl.stack.Contains q → ¬(OnPong.itemsArea l).Contains q →
      n.read q = m.read q) : Shield code (byteView m) (byteView n) :=
  Shield.items v free (fun q hit => kept q (cover q hit))

theorem parser_framed (v : l.Valid d)
    (free : ∀ q, code q → ¬l.scratch.Contains q)
    (work : s.regs.r15 = l.scratch.base)
    (ptr : s.regs.r12 = (encodedArea l).base)
    (away : LinkFree code s)
    (cover : ∀ q, code q → ¬pl.stack.Contains q)
    (kept : let call := decodeCall base dest (enterState base l s)
            ∀ q, ¬pl.stack.Contains q → ¬(OnPong.itemsArea l).Contains q →
              t.mem.read q = call.mem.read q)
    (same : u.mem = t.mem)
    (keep : Retained l (byteView s.mem) (byteView u.mem)) (regs : Carried s u) :
    Framed l code s u := by
  let call := decodeCall base dest (enterState base l s)
  have prior : Shield code (byteView s.mem) (byteView call.mem) := by
    have start := enter_shield (base := base) v free work ptr
    let z := enterState base l s
    have sp : z.regs.rsp = s.regs.rsp := by
      simp only [z,enterState,itemsState,itemsCapacityState,decodeArgsState,rdi_stack,putWord,rsi_stack]
    have clear : LinkFree code z := by unfold LinkFree; rw [sp]; exact away
    exact start.trans (link_at_decoder z base dest clear)
  have moved : Shield code (byteView call.mem) (byteView t.mem) :=
    shield_items v free cover kept
  refine ⟨keep,?_,regs.sp,regs.fixed⟩
  rw [same]
  exact prior.trans moved

theorem invoke_shield (base : Address) (v : BitVec 8) (h : Handler)
    (away : LinkFree code s) :
    let call := invokeState base h (routeState base v s (some h))
    Shield code (byteView s.mem) (byteView call.mem) := by
  have held := link_shield s.mem _ (sitePC base (resume h)) away
  cases h <;> exact held

theorem unsupported_frame (base : Address) (v : BitVec 8) (s : Cpu) :
    let z := routeState base v s none
    z.regs.rsp = s.regs.rsp ∧ fixedRegs z = fixedRegs s := by
  exact ⟨rfl,rfl⟩

end Discv5.HandleMessage.X86_64
