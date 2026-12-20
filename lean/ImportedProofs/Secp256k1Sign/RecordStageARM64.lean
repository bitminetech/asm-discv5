import ImportedProofs.Secp256k1Sign.RecordGrantARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.Baseline (Address)
open Discv5.RLPBytes.ARM64 (Entry Access continuation output length input SamePublic)

set_option maxRecDepth 28000
set_option maxHeartbeats 2400000

structure FieldStage (l : LinkLayout) (base state work : Address)
    (x : Input) (sk : Vector UInt8 32) (i : Nat) (pc : Address) (buf : Bytes) (s : State) : Prop where
  grant : LoopGrant l base state work s.mem
  atPC : s.pc = pc
  live : s.status = .Running
  stack : s.sp = work
  table : StateInput s.mem state x sk
  cursor : s.readReg64 .x0 = work + BitVec.ofNat 64 buf.length
  stateReg : s.readReg64 .x19 = state
  left : s.readReg64 .x21 = BitVec.ofNat 64 (x.entries.length - i)
  slot : s.readReg64 .x22 = location state i
  prior : Buffer s.mem work buf

structure FieldRun (l : LinkLayout) (base state work : Address) (x : Input)
    (sk : Vector UInt8 32) (i : Nat) (e : EntrySet.Entry) (part : Part)
    (s u t : State) (events : List Access) : Prop where
  code : runDecoded (args part ++ [branch l part.edge]) s = u
  pc : s.pc = base + startOff part
  argsOK : FieldArgs l base part s u
  grant : Entry u
  stack : u.sp = work
  pos : FieldPosition state work x sk i e part u
  done : EncodedField (part.contents e) u t events
  next : FieldStage l base state work x sk i (resume base part)
    (part.prefix x i e ++ field (part.contents e)) t

variable {base state work : Address} {l : LinkLayout} {x : Input} {i : Nat} {e : EntrySet.Entry}
  {sk : Vector UInt8 32} {part : Part} {s u t : State} {events : List Access}

theorem field_execution (l : LinkLayout) (pc : s.pc = base + startOff part)
    (read : s.mem.canRead (part.sizeAddress (s.readReg64 .x22)) 1 = true) :
    runDecoded (args part ++ [branch l part.edge]) s = fieldCall l base part s := by
  rw [run_append,fieldCall]
  apply call_effect
  have ret := (field_args l base part s read).link
  change (runDecoded (args part) s).pc + 4 = _ at ret
  rw [pc,BitVec.add_assoc] at ret
  rw [← BitVec.add_sub_cancel (runDecoded (args part) s).pc 4,ret,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  cases part <;> rfl

theorem FieldStage.run (it : Iteration x i e)
    (start : FieldStage l base state work x sk i (base + startOff part) (part.prefix x i e) s) :
    ∃ u t events, FieldRun l base state work x sk i e part s u t events := by
  have read := start.grant.read_size it part start.slot
  have prep := field_args l base part s read
  have pos := prep.position start.table it start.slot start.cursor start.prior
  have loan := start.grant.window start.atPC start.live start.stack prep
  obtain ⟨t,events,done,table,buf,cursor,reg,left,slot⟩ := pos.run loan
  have stack := prep.stack.trans start.stack
  refine ⟨_,t,events,field_execution l start.atPC read,start.atPC,prep,pos.entry loan,stack,pos,done,
    ?_,?_,done.restored.2.2.1,done.restored.2.1.trans stack,table,cursor,
    reg.trans (prep.state.trans start.stateReg),left.trans (prep.remaining.trans start.left),
    slot.trans (prep.slot.trans start.slot),buf⟩
  · have fit := (it.part part).2.1
    have ptr : (output (fieldCall l base part s)).base =
        work + BitVec.ofNat 64 (part.prefix x i e).length := pos.cursor
    rw [done.memory,ptr,prep.memory]
    exact start.grant.write _ _ (by omega)
  · rw [done.restored.1,continuation,prep.link,start.atPC,resume]

theorem FieldRun.bound (run : FieldRun l base state work x sk i e part s u t events) :
    events.length ≤ 51 + 5 * (part.contents e).length := by
  have count := run.pos.size.trans (run.pos.table.part run.pos.iteration part).1
  exact count ▸ run.done.bound

theorem FieldRun.public {sk' : Vector UInt8 32} {s' u' t' : State} {events' : List Access}
    (one : FieldRun l base state work x sk i e part s u t events)
    (two : FieldRun l base state work x sk' i e part s' u' t' events') :
    events = events' := by
  apply field_trace one.grant two.grant _ one.done two.done
  have size (m : State) (key : Vector UInt8 32)
      (p : FieldPosition state work x key i e part m) :
      (length m).toNat = (part.contents e).length :=
    p.size.trans (p.table.part p.iteration part).1
  refine ⟨one.argsOK.targetPC.trans two.argsOK.targetPC.symm,one.pos.cursor.trans two.pos.cursor.symm,
    one.pos.source.trans two.pos.source.symm,BitVec.eq_of_toNat_eq
      ((size _ _ one.pos).trans (size _ _ two.pos).symm),?_,one.stack.trans two.stack.symm,?_⟩
  · rw [part_bytes part one.pos.table one.pos.iteration one.pos.source one.pos.size,
      part_bytes part two.pos.table two.pos.iteration two.pos.source two.pos.size]
  · rw [continuation,continuation,one.argsOK.link,two.argsOK.link,one.pc,two.pc]

end Discv5.RecordBuild.ARM64
