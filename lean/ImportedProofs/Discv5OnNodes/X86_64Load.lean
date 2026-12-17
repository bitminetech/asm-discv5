import ImportedProofs.Discv5OnNodes.X86_64MatchPost
namespace Discv5.LoadBE.X86_64
open Discv5.Baseline X86

structure NodesHost (authority : Authority) (s : Cpu) (image : Address → Prop) : Prop where
  text : ∀ q, (code s).Contains q → image q
  loaded : ImageLoaded s.rip s.mem
  codeExtent : (code s).Valid
  returnStackCanonical : canonical (s.regs.rsp + 8) = true
  exitTarget : canonical (s.rip + 25#64) = true
  loopTarget : canonical (s.rip + 2#64) = true
  executable : ∀ addr, (code s).Contains addr → authority.executable addr
  inputReadable : ∀ addr, (borrowed s 8).Contains addr → authority.readable addr
  stackReadable : ∀ addr, (returnWord s).Contains addr → authority.readable addr
  returnsOutside : ¬ (code s).Contains (continuation s)
  returnExecutable : authority.executable (continuation s)

end Discv5.LoadBE.X86_64

namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

structure LoadArgs (l : Layout) (s : Cpu) : Prop where
  pointer : s.regs.rdi = l.scratch.base+64
  count : s.regs.rsi = 8#64

variable {u : Cpu} {authl : LoadBE.X86_64.Authority}

theorem load_entry (o : Start l i d code initial)
    (call : Handoff l code initial u s (childPC initial.rip .load_be) (sitePC initial.rip 29))
    (arg : LoadArgs l s) (host : LoadBE.X86_64.NodesHost authl s code) :
    LoadBE.X86_64.Entry authl s 8 := by
  have v := o.before.valid
  have extent : (l.scratch.base+64).toNat + 8 ≤ 2^64 :=
    (SendMessage.offset_within (off := 64) (n := 8) v.scratch.1 (by have := v.room; omega) (by decide)).1
  refine ⟨call.live,by decide,arg.count,host.loaded,host.codeExtent,?_,(call.link o).1,
    (call.bounds o).2.1,call.direction,host.returnStackCanonical,host.exitTarget,host.loopTarget,?_,
    host.executable,host.inputReadable,host.stackReadable,host.returnsOutside,host.returnExecutable⟩
  · rw [LoadBE.X86_64.borrowed,arg.pointer]; exact extent
  · rw [show LoadBE.X86_64.continuation s = sitePC initial.rip 29 from call.back]
    exact o.valid _

theorem load_bytes (s : Cpu) (a : Word) (n : Nat) :
    LoadBE.X86_64.inputBytes s.mem a n =
      (Copy.ARM64.readBytes (byteView s.mem) a n).map UInt8.ofBitVec := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [LoadBE.X86_64.inputBytes,Copy.ARM64.readBytes,List.map_cons,ih]
    rfl

theorem load_result (data : Supplied l i d (byteView s.mem)) (full : i.id.length = 8)
    (arg : LoadArgs l s) {ys} (entry : LoadBE.X86_64.Entry authl s 8)
    (run : LoadBE.X86_64.Completed s t ys) :
    t.regs.rax = identifier i := by
  have out := X86_64.discv5_load_be.equal.reference authl s 8 t ys entry run
  have id := data.id full
  unfold readId at id
  have answer := out.1
  rw [LoadBE.X86_64.payload,arg.pointer,load_bytes,id] at answer
  rw [identifier,← answer,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Discv5.OnNodes.X86_64
