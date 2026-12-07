import Proofs.Discv5ENRTextDecodeX86_64DecodeLoop
import Proofs.Discv5ENRTextDecodeX86_64Publish
import Proofs.Discv5ENRTextDecodeX86_64Memory

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

def publishTraceAt (base dest : Address) (length : Nat) : List Access :=
  [writing base 293 8 (dest+8#64) 8 24,plain base 301 4,plain base 305 3,
    writing base 308 4 (dest+16#64) 8 (BitVec.ofNat 64 length),plain base 312 2]

structure DecodeReady (s u : Cpu) : Prop where
  bytes : readBytes u.mem (bodyAddress s) (bodySize s) = bodyBytes s
  memory : u.mem = initialSpills s
  source : u.regs.rbx = bodyAddress s
  remaining : u.regs.r12.toNat = bodySize s
  dest : u.regs.r13 = record s+24#64
  record : u.regs.rbp = record s
  stack : u.regs.rsp = s.regs.rsp-56#64
  accumulator : u.regs.r14 = 0#64
  held : u.regs.r15 = 0#64

set_option maxHeartbeats 4000000 in
theorem write_decoded {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 52 u)
    (setup : DecodeReady s u) (large : 4 ≤ (count s).toNat) (symbols : List (BitVec 6))
    (parsed : (bodyBytes s).mapM alphabet = some symbols)
    (capacity : 24+(groups symbols).length ≤ (size s).toNat) :
    ∃ t, Retires s.rip u (decodeTrace s.rip (bodyAddress s) (record s+24#64) 0 0 (bodyBytes s) symbols ++
      publishTraceAt s.rip (record s) (groups symbols).length) t ∧
      Cursor s.rip 89 t ∧ t.mem = canonicalOutput s (groups symbols) ∧
      t.regs.rax = 0#64 ∧ t.regs.rsp = s.regs.rsp-56#64 := by
  have outSpan : span (recordRegion s) (record s+24#64) (groups symbols).length :=
    output_span entry (off:=24) (by omega)
  have count : (bodyBytes s).length = bodySize s :=
    Discv5.Copy.X86_64.readBytes_length _ _ _
  have tail : readBytes u.mem u.regs.rbx (bodyBytes s).length = bodyBytes s := by
    rw [setup.source,count]
    exact setup.bytes
  have outputEq : stream u.regs.r14 u.regs.r15.toNat symbols = groups symbols := by
    rw [setup.held]
    exact stream_groups _ _
  have lease : DecodeGrant s.rip u.regs.rbx u.regs.r13 (bodyBytes s).length
      (stream u.regs.r14 u.regs.r15.toNat symbols).length := by
    rw [count,setup.source,setup.dest,outputEq]
    constructor
    · intro i hi j hj eq
      exact entry.inputSeparate _ (text_body_span entry large i hi) (eq ▸ outSpan j hj)
    · intro i hi j hj eq
      exact entry.codeSeparate _ (offset_in entry.codeExtent hi) (eq ▸ outSpan j hj)
  obtain ⟨q,rq,cq,memory,pointer,recordReg,stackReg⟩ := decode_loop entry (bodyBytes s) start symbols parsed
    (setup.remaining.trans count.symm) tail (by rw [setup.held]; decide) lease
  rw [setup.memory,setup.dest,outputEq] at memory
  rw [setup.dest,outputEq] at pointer
  rw [setup.source,setup.dest,setup.accumulator,setup.held] at rq
  have baseEq := recordReg.trans setup.record
  have bytesWritten : writtenLength q = BitVec.ofNat 64 (groups symbols).length := by
    unfold writtenLength
    rw [pointer,baseEq,BitVec.add_comm (record s+24#64),BitVec.add_sub_cancel]
  have offset : ImageLoaded s.rip (offsetWritten q) := by
    unfold offsetWritten
    rw [baseEq]
    exact code_after_output entry cq.loaded (output_span entry (off:=8) (by omega))
  have length : ImageLoaded s.rip (publishMemory q) := by
    unfold publishMemory
    rw [baseEq]
    exact code_after_output entry offset (output_span entry (off:=16) (by omega))
  obtain ⟨t,rt,ct,mem,status,sp⟩ := publish_result cq offset length
  have publishEq : publishTrace s.rip q = publishTraceAt s.rip (record s) (groups symbols).length := by
    unfold publishTrace publishTraceAt
    rw [baseEq,bytesWritten]
  rw [publishEq] at rt
  refine ⟨t,rq.trans rt,ct,?_,status,(sp.trans stackReg).trans setup.stack⟩
  rw [mem,publishMemory,offsetWritten,baseEq,bytesWritten,memory]
  rfl

end Discv5.ENRTextDecode.X86_64
