import ImportedProofs.Secp256k1Sign.RecordSpace
import ImportedProofs.Secp256k1Sign.RecordArgsARM64

namespace Discv5.RecordBuild.ARM64
open Arm64
open Discv5.Baseline (Address Region)
open Discv5.RLPBytes.ARM64 (Entry input output code ImageLoaded continuation dst src length dataBytes result)

set_option maxRecDepth 25000
set_option maxHeartbeats 1800000

structure FieldWindow (state work : Address) (s : State) : Prop extends Space state work where
  live : s.status = .Running
  stack : s.sp.toNat % 16 = 0
  image : ImageLoaded s.pc s.mem
  imageExtent : (code s).Valid
  separate : (code s).Disjoint ⟨work,2112⟩
  readable : ∀ q, (⟨state,2096⟩ : Region).Contains q → s.mem.canRead q 1 = true
  writable : ∀ q, (⟨work,2112⟩ : Region).Contains q → s.mem.canWrite q 1 = true
  linkAligned : (continuation s).toNat % 4 = 0
  linkOutside : ¬(code s).Contains (continuation s)
  executable : s.mem.canExec (continuation s) 4 = true

structure FieldPosition (state work : Address) (x : Input) (sk : Vector UInt8 32)
    (i : Nat) (e : EntrySet.Entry) (part : Part) (s : State) : Prop where
  table : StateInput s.mem state x sk
  iteration : Iteration x i e
  source : src s = part.dataAddress (location state i)
  size : (length s).toNat = (s.mem.read8 (part.sizeAddress (location state i))).toNat
  cursor : dst s = work + BitVec.ofNat 64 (part.prefix x i e).length
  prior : Buffer s.mem work (part.prefix x i e)

variable {state work : Address} {x : Input} {sk : Vector UInt8 32}
    {i : Nat} {e : EntrySet.Entry} {part : Part} {s t : State} {l : LinkLayout} {base : Address}

theorem FieldArgs.position (args : FieldArgs l base part s t) (input : StateInput s.mem state x sk)
    (it : Iteration x i e) (slot : s.readReg64 .x22 = location state i)
    (cursor : s.readReg64 .x0 = work + BitVec.ofNat 64 (part.prefix x i e).length)
    (prior : Buffer s.mem work (part.prefix x i e)) : FieldPosition state work x sk i e part t := by
  refine ⟨args.memory.symm ▸ input,it,?_,?_,args.pointer.trans cursor,args.memory.symm ▸ prior⟩
  · exact args.source.trans (congrArg part.dataAddress slot)
  · rw [length,args.size,slot,args.memory]
    rw [BitVec.zeroExtend,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]

theorem FieldPosition.sizes (pos : FieldPosition state work x sk i e part s) :
    input s = ⟨part.dataAddress (location state i),(part.contents e).length⟩ ∧
    output s = window work (part.prefix x i e).length (field (part.contents e)).length := by
  have data := part_bytes part pos.table pos.iteration pos.source pos.size
  have count := pos.size.trans (pos.table.part pos.iteration part).1
  rw [input,output,result,pos.cursor,data,pos.source,count]
  exact ⟨rfl,rfl⟩

theorem FieldPosition.entry (pos : FieldPosition state work x sk i e part s)
    (loan : FieldWindow state work s) : Entry s := by
  obtain ⟨read,write,endOK,apart⟩ := loan.toSpace.field_regions pos.iteration part
  obtain ⟨source,dest⟩ := pos.sizes
  refine ⟨loan.live,loan.image,?_,?_,?_,loan.imageExtent,?_,?_,?_,?_,loan.stack,
    loan.linkAligned,loan.linkOutside,loan.executable⟩
  · rw [source]; exact read.valid
  · rw [dest]; exact write.valid
  · rw [dest]; exact endOK
  · rw [dest]; exact fun q hit inside => loan.separate q hit (write.contained q inside)
  · rw [source,dest]; exact apart
  · rw [source]
    intro j fit
    exact loan.readable _ (read.contained _ (offset_in read.valid fit))
  · rw [dest]
    intro j fit
    exact loan.writable _ (write.contained _ (offset_in write.valid fit))

theorem FieldPosition.run (pos : FieldPosition state work x sk i e part s)
    (loan : FieldWindow state work s) :
    ∃ t trace, EncodedField (part.contents e) s t trace ∧
      StateInput t.mem state x sk ∧ Buffer t.mem work (part.prefix x i e ++ field (part.contents e)) ∧
      t.readReg64 .x0 = work + BitVec.ofNat 64 (part.prefix x i e ++ field (part.contents e)).length ∧
      t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
      t.readReg64 .x22 = s.readReg64 .x22 := by
  obtain ⟨t,trace,done⟩ := encode_part part pos.table pos.iteration pos.source pos.size (pos.entry loan)
  have room := (pos.iteration.part part).2.1
  have ptr : (output s).base = work + BitVec.ofNat 64 (part.prefix x i e).length := pos.cursor
  have regs := done.restored.2.2.2.registers
  refine ⟨t,trace,done,?_,done.project pos.prior (by omega) ptr,?_,regs 19#5 (by decide),
    regs 21#5 (by decide),regs 22#5 (by decide)⟩
  · rw [done.memory,ptr]
    exact pos.table.keep (loan.toSpace.kept _ _ _ (by omega))
  · rw [done.cursor,ptr,List.length_append,BitVec.ofNat_add,BitVec.add_assoc]

end Discv5.RecordBuild.ARM64
