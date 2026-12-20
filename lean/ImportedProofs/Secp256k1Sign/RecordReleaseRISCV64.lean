import ImportedProofs.Secp256k1Sign.RecordFinishRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPBytes.RISCV64 (link textRegion)

variable {s t u : CPU} {a b c d n : RegisterMachine} {layout : TranslatedMemory} {p : Placement}
    {xs : List RLPHeader.RISCV64.Access} {ys : List RLPBytes.RISCV64.Access}
    {plan env : Policy layout p} {tick now : Nat}

open Discv5.Reseed.RISCV64 (applyHistory_system applyHistory_frame)
variable {initial v : CPU} {entered start f : RegisterMachine} {events : List Copy.RISCV64.Access}

open Discv5.Reseed.RISCV64 (NativeEffects)
attribute [local irreducible] reference

open Discv5.Copy.RISCV64 (pointer sourcePointer count SamePublic)

theorem PublishArgs.regs {bs : Bytes} (h : PublishArgs l v u state work bs)
    (view : VirtualState layout b u) (top : v.reg 2 + 112 = work) :
    pointer b = state + 192 ∧ sourcePointer b = work + 1808 ∧
      Copy.RISCV64.count b = BitVec.ofNat 64 bs.length ∧ b.regs.get? .x2 = some (work - 112) ∧
      Copy.RISCV64.link b = linkedAddress l + 0xf8 := by
  have dst := view.regs.gprs 10
  have src := view.regs.gprs 11
  have len := view.regs.gprs 12
  have sp := view.regs.gprs 2
  have ra := view.regs.gprs 1
  rw [show readGpr b 10 = (b.regs.get? .x10).map id from rfl,Option.map_id,id_eq,h.dst] at dst
  rw [show readGpr b 11 = (b.regs.get? .x11).map id from rfl,Option.map_id,id_eq,h.src] at src
  rw [show readGpr b 12 = (b.regs.get? .x12).map id from rfl,Option.map_id,id_eq,h.count] at len
  rw [show readGpr b 2 = (b.regs.get? .x2).map id from rfl,Option.map_id,id_eq,h.top] at sp
  rw [show readGpr b 1 = (b.regs.get? .x1).map id from rfl,Option.map_id,id_eq,h.back] at ra
  rw [pointer,sourcePointer,Copy.RISCV64.count,Copy.RISCV64.link,dst,src,len,sp,ra,← top,BitVec.add_sub_cancel]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Produced.stack
    (one : Produced layout p l state work x sk m sig initial entered plan tick s start v f xs ys events) :
    v.reg 2 + 112 = work := by
  cases one with
  | run _ _ _ _ _ _ _ _ _ _ sp _ => exact sp

theorem Publication.public {sk' m' sig' initial' entered' s' start' v' f' xs' ys' events' out out' first second}
    (one : Produced layout p l state work x sk m sig initial entered plan tick s start v f xs ys events)
    (two : Produced layout p l state work x sk' m' sig' initial' entered' env now s' start' v' f' xs' ys' events')
    (left : Publication layout p l state work x sig plan (payloadTick l tick xs ys + events.length)
      v (resumeAt plan (payloadTick l tick xs ys) events f) out n first)
    (right : Publication layout p l state work x sig' env (payloadTick l now xs' ys' + events'.length)
      v' (resumeAt env (payloadTick l now xs' ys') events' f') out' d second)
    (release : reference x sk = reference x sk') : first = second := by
  have size := (one.public two release).2.2.2.1
  cases left with
  | reject big _ =>
    cases right with
    | reject => rfl
    | release fit => omega
  | release small _ _ _ view args copy _ _ _ _ _ _ _ =>
    cases right with
    | reject big => omega
    | release fit _ _ _ view' args' copy' _ _ _ _ _ _ _ =>
      obtain ⟨dst,src,len,stack,back⟩ := args.regs view one.stack
      obtain ⟨dst',src',len',stack',back'⟩ := args'.regs view' two.stack
      rw [size] at len
      exact copy.public copy' ⟨dst.trans dst'.symm,src.trans src'.symm,congrArg BitVec.toNat (len.trans len'.symm),
        stack.trans stack'.symm,back.trans back'.symm⟩

end Discv5.RecordBuild.RISCV64
