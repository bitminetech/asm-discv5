import ImportedProofs.Secp256k1Sign.RecordEnvelope
import ImportedProofs.Secp256k1Sign.RecordWriteX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address Region)
open X86
open Crypto.X86_64 (byteView)
open Discv5.RLPHeader.X86_64

set_option maxRecDepth 28000
set_option maxHeartbeats 1800000

structure HeaderWindow (a : Authority) (state work : Address) (s : Cpu) : Prop extends Space state work where
  live : s.ms = none
  loaded : ImageLoaded s.rip s.mem
  codeExtent : (code s).Valid
  stackExtent : (returnSlot s).Valid
  codeSeparate : (code s).Disjoint ⟨work,2112⟩
  stackSeparate : (returnSlot s).Disjoint ⟨work,2112⟩
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  returnStackCanonical : canonical (s.regs.rsp + 8#64) = true
  codeCanonical : ∀ off < 70, canonical (s.rip + BitVec.ofNat 64 off) = true
  returnTarget : canonical (continuation s) = true
  codeExecutable : ∀ addr, (code s).Contains addr → a.executable addr
  writable : ∀ q, (⟨work,2112⟩ : Region).Contains q → a.writable q
  stackReadable : ∀ addr, (returnSlot s).Contains addr → a.readable addr
  returnOutside : ¬ (code s).Contains (continuation s)
  returnExecutable : a.executable (continuation s)

structure HeaderPosition (kind : Envelope) (work : Address) (x : Input) (s : Cpu) : Prop where
  early : (payload x).length ≤ 233
  dest : s.regs.rdi = kind.dest work
  size : s.regs.rsi = BitVec.ofNat 64 (kind.amount (payload x).length)
  listTag : s.regs.rdx = 0xc0#64

variable {state work : Address} {x : Input} {kind : Envelope} {s t : Cpu} {a : Authority}

theorem HeaderPosition.extent (pos : HeaderPosition kind work x s) :
    output s = kind.span work (payload x).length := by
  rw [output,result,pos.dest,pos.size,pos.listTag]
  rfl

theorem HeaderPosition.entry (pos : HeaderPosition kind work x s)
    (loan : HeaderWindow a state work s) : Entry a s := by
  obtain ⟨dest,room⟩ := kind.region loan.toSpace pos.early
  refine ⟨loan.live,loan.loaded,.inr pos.listTag,loan.codeExtent,?_,?_,loan.stackExtent,?_,?_,
    loan.stackAligned,loan.directionClear,loan.returnStackCanonical,loan.codeCanonical 16 (by decide),
    loan.codeCanonical 46 (by decide),loan.returnTarget,loan.codeExecutable,?_,loan.stackReadable,
    loan.returnOutside,loan.returnExecutable⟩
  · rw [pos.extent]; exact dest.valid
  · rw [pos.extent]; exact room
  · rw [pos.extent]; exact fun q hit inside => loan.codeSeparate q hit (dest.contained q inside)
  · rw [pos.extent]; exact fun q hit inside => loan.stackSeparate q hit (dest.contained q inside)
  · rw [pos.extent]; exact fun q inside => loan.writable q (dest.contained q inside)

theorem HeaderPosition.run (pos : HeaderPosition kind work x s)
    (loan : HeaderWindow a state work s)
    (prior : Buffer (byteView s.mem) work (payload x)) :
    ∃ t trace, EncodedHeader a (BitVec.ofNat 64 (kind.amount (payload x).length)) s t trace ∧
      Envelope.Written kind state work x (byteView s.mem) (byteView t.mem) ∧
      t.regs.rax = kind.dest work + BitVec.ofNat 64 (kind.bytes (payload x).length).length := by
  obtain ⟨t,trace,done⟩ := encode_header (pos.entry loan) pos.size pos.listTag
  have ptr : (output s).base = kind.dest work := pos.dest
  refine ⟨t,trace,done,?_,?_⟩
  · rw [done.memory,ptr,write_projection]
    exact kind.written loan.toSpace pos.early prior
  · rw [done.cursor,ptr];rfl

end Discv5.RecordBuild.X86_64
