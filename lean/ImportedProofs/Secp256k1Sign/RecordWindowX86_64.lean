import ImportedProofs.Secp256k1Sign.RecordSpace
import ImportedProofs.Secp256k1Sign.RecordWriteX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address Region)
open Discv5.RLPBytes.X86_64

set_option maxRecDepth 25000
set_option maxHeartbeats 1800000

structure FieldWindow (a : Authority) (state work : Address) (s : Cpu) : Prop extends Space state work where
  live : s.ms = none
  loaded : ImageLoaded s.rip s.mem
  codeExtent : (code s).Valid
  stackExtent : (returnSlot s).Valid
  codeSeparate : (code s).Disjoint ⟨work,2112⟩
  stackSeparate : (returnSlot s).Disjoint ⟨work,2112⟩
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  returnStackCanonical : canonical (s.regs.rsp + 8#64) = true
  codeCanonical : ∀ off < 109, canonical (s.rip + BitVec.ofNat 64 off) = true
  returnTarget : canonical (continuation s) = true
  codeExecutable : ∀ addr, (code s).Contains addr → a.executable addr
  writable : ∀ q, (⟨work,2112⟩ : Region).Contains q → a.writable q
  readable : ∀ q, (⟨state,2096⟩ : Region).Contains q → a.readable q
  stackReadable : ∀ addr, (returnSlot s).Contains addr → a.readable addr
  returnOutside : ¬ (code s).Contains (continuation s)
  returnExecutable : a.executable (continuation s)

structure FieldPosition (state work : Address) (x : Input) (sk : Vector UInt8 32)
    (i : Nat) (e : EntrySet.Entry) (part : Part) (s : Cpu) : Prop where
  table : StateInput (byteView s.mem) state x sk
  iteration : Iteration x i e
  source : src s = part.dataAddress (location state i)
  size : (length s).toNat = (s.mem.read (part.sizeAddress (location state i))).toNat
  cursor : dst s = work + BitVec.ofNat 64 (part.prefix x i e).length
  prior : Buffer (byteView s.mem) work (part.prefix x i e)

variable {state work : Address} {x : Input} {sk : Vector UInt8 32}
    {i : Nat} {e : EntrySet.Entry} {part : Part} {s t : Cpu} {a : Authority}

theorem FieldPosition.sizes (pos : FieldPosition state work x sk i e part s) :
    input s = ⟨part.dataAddress (location state i),(part.contents e).length⟩ ∧
    output s = window work (part.prefix x i e).length (field (part.contents e)).length := by
  have data := part_bytes part pos.table pos.iteration pos.source pos.size
  have count := pos.size.trans (pos.table.part pos.iteration part).1
  change _ ∧ (⟨dst s,(result s).length⟩ : Region) = _
  rw [input,result,pos.cursor,data,pos.source,count]
  exact ⟨rfl,rfl⟩

theorem FieldPosition.entry (pos : FieldPosition state work x sk i e part s)
    (loan : FieldWindow a state work s) : Entry a s := by
  obtain ⟨read,write,endOK,apart⟩ := loan.toSpace.field_regions pos.iteration part
  obtain ⟨source,dest⟩ := pos.sizes
  refine ⟨loan.live,loan.loaded,loan.codeExtent,?_,?_,?_,loan.stackExtent,?_,?_,?_,
    loan.stackAligned,loan.directionClear,loan.returnStackCanonical,loan.codeCanonical,
    loan.returnTarget,loan.codeExecutable,?_,?_,loan.stackReadable,loan.returnOutside,loan.returnExecutable⟩
  · rw [source]; exact read.valid
  · rw [dest]; exact write.valid
  · rw [dest]; exact endOK
  · rw [dest]; exact fun q hit inside => loan.codeSeparate q hit (write.contained q inside)
  · rw [source,dest]; exact apart
  · rw [dest]; exact fun q hit inside => loan.stackSeparate q hit (write.contained q inside)
  · rw [dest]; exact fun q inside => loan.writable q (write.contained q inside)
  · rw [source]; exact fun q inside => loan.readable q (read.contained q inside)

theorem FieldPosition.run (pos : FieldPosition state work x sk i e part s)
    (loan : FieldWindow a state work s) :
    ∃ t trace, EncodedField a (part.contents e) s t trace ∧
      StateInput (byteView t.mem) state x sk ∧ Buffer (byteView t.mem) work (part.prefix x i e ++ field (part.contents e)) ∧
      t.regs.rax = work + BitVec.ofNat 64 (part.prefix x i e ++ field (part.contents e)).length ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 := by
  obtain ⟨t,trace,done⟩ := encode_part part pos.table pos.iteration pos.source pos.size (pos.entry loan)
  have room := (pos.iteration.part part).2.1
  have ptr : (output s).base = work + BitVec.ofNat 64 (part.prefix x i e).length := pos.cursor
  have regs := done.restored.2.2.2.symm
  refine ⟨t,trace,done,?_,done.project pos.prior (by omega) ptr,?_,?_,?_,?_,?_⟩
  · rw [done.memory,ptr,write_projection]
    exact pos.table.keep (loan.toSpace.kept _ _ _ (by omega))
  · rw [done.cursor,ptr,List.length_append,BitVec.ofNat_add,BitVec.add_assoc]
  · exact (show (protectedState t).regs.rbx = (protectedState s).regs.rbx from
      congrArg (fun c : Cpu => c.regs.rbx) regs)
  · exact (show (protectedState t).regs.r12 = (protectedState s).regs.r12 from
      congrArg (fun c : Cpu => c.regs.r12) regs)
  · exact (show (protectedState t).regs.r13 = (protectedState s).regs.r13 from
      congrArg (fun c : Cpu => c.regs.r13) regs)
  · exact (show (protectedState t).regs.r14 = (protectedState s).regs.r14 from
      congrArg (fun c : Cpu => c.regs.r14) regs)

end Discv5.RecordBuild.X86_64
