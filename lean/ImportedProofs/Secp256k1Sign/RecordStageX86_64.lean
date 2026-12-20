import ImportedProofs.Secp256k1Sign.RecordGrantX86_64
namespace Discv5.RecordBuild.X86_64
open X86
open Discv5.RLPBytes.X86_64 (Authority ImageLoaded Entry Access continuation length protectedState)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)

set_option maxRecDepth 26000
set_option maxHeartbeats 2100000

structure Head (base state work : Val) (x : Input) (sk : Vector UInt8 32)
    (i : Nat) (pc : Val) (buf : Bytes) (s : Cpu) : Prop where
  atPC : s.rip = pc
  live : s.ms = none
  loaded : ImageLoaded (bytePC base) s.mem
  stack : s.regs.rsp = work
  direction : s.flags.df = false
  table : StateInput (byteView s.mem) state x sk
  cursor : s.regs.rax = work + BitVec.ofNat 64 buf.length
  stateReg : s.regs.rbx = state
  index : s.regs.r12 = BitVec.ofNat 64 i
  prior : Buffer (byteView s.mem) work buf

structure FieldRun (a : Authority) (l : LinkLayout) (base state work : Val)
    (x : Input) (sk : Vector UInt8 32) (i : Nat) (e : EntrySet.Entry) (part : Part)
    (s u t : Cpu) (events : List Access) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (argsOffset part)
  live : s.ms = none
  sp : s.regs.rsp = work
  slot : s.regs.r13 = location state i
  code : execute (args part ++ [branch part.edge l]) s = u
  atCall : (execute (args part) s).rip = base + BitVec.ofNat 64 (site part.edge)
  target : u.rip = bytePC base
  stack : u.regs.rsp = work - 8#64
  back : continuation u = resume base part
  entry : Entry a u
  pos : FieldPosition state work x sk i e part u
  done : EncodedField a (part.contents e) u t events
  next : Head base state work x sk i (resume base part)
    (part.prefix x i e ++ field (part.contents e)) t
  kept : t.regs.r13 = location state i

variable {a : Authority} {base state work : Val} {x : Input} {sk : Vector UInt8 32}
    {i : Nat} {pc : Val} {buf : Bytes} {s u t : Cpu} {part : Part}
    {e : EntrySet.Entry} {events : List Access} {l : LinkLayout}

theorem Head.keep (h : Head base state work x sk i pc buf s) (kept : Stable s t)
    {pc' : Val} {j : Nat} (ip : t.rip = pc') (idx : t.regs.r12 = BitVec.ofNat 64 j) :
    Head base state work x sk j pc' buf t := by
  refine ⟨ip,kept.live,?_,kept.stack.trans h.stack,kept.direction.trans h.direction,?_,
    kept.cursor.trans h.cursor,kept.stateReg.trans h.stateReg,idx,?_⟩
  · rw [kept.memory];exact h.loaded
  · rw [kept.memory];exact h.table
  · rw [kept.memory];exact h.prior

theorem Head.field (l : LinkLayout) (it : Iteration x i e)
    (g : LoopGrant a base state work)
    (start : Head base state work x sk i (base + BitVec.ofNat 64 (argsOffset part)) (part.prefix x i e) s)
    (slot : s.regs.r13 = location state i) :
    ∃ u t events, FieldRun a l base state work x sk i e part s u t events := by
  let r := execute (args part) s
  let v := enter part.edge l base r
  have prep := field_args part s start.live
  obtain ⟨pos,ret,stack,reg,index,addr⟩ := prep.position l base start.table it slot start.cursor
    start.prior (by rw [start.stack];exact g.push)
  have dir := (args_direction s part start.live).trans start.direction
  have window := g.window prep start.loaded start.stack dir ret
  have ip : r.rip = base + BitVec.ofNat 64 (site part.edge) := by
    rw [prep.pc,start.atPC,← (args_decode l part).2,BitVec.ofNat_add,BitVec.add_assoc]
  have dest : v.rip = bytePC base := by cases part <;> rfl
  have sp : v.regs.rsp = work - 8#64 := stack.trans (congrArg (· - 8#64) start.stack)
  have canonicalEntry : canonical (base + BitVec.ofInt 64 (targetOffset l part.edge)) = true := by
    have h := g.codeCanonical 0 (by decide)
    simp only [BitVec.add_zero] at h
    cases part <;> exact h
  obtain ⟨t,events,done,table,prior,cursor,stateReg,idx,ptr,_⟩ := pos.run window
  refine ⟨v,t,events,start.atPC,start.live,start.stack,slot,?_,ip,dest,sp,ret,pos.entry window,pos,done,
    ⟨done.restored.1.trans ret,done.restored.2.2.1,g.after window dest pos done,?_,?_,table,cursor,
    stateReg.trans (reg.trans start.stateReg),idx.trans (index.trans start.index),prior⟩,ptr.trans (addr.trans slot)⟩
  · rw [Crypto.Poly1305.X86_64.execute_append]
    exact enter_effect part.edge l base r prep.live ip canonicalEntry
  · rw [done.restored.2.1,sp,BitVec.sub_add_cancel]
  · have df : t.flags.df = v.flags.df :=
      (show (protectedState t).flags.df = (protectedState v).flags.df from
        congrArg (fun c : Cpu => c.flags.df) done.restored.2.2.2.symm)
    exact df.trans dir

theorem FieldRun.bound (run : FieldRun a l base state work x sk i e part s u t events) :
    events.length ≤ 76 + (part.contents e).length := by
  have size := run.pos.size.trans (run.pos.table.part run.pos.iteration part).1
  exact size ▸ run.done.bound

theorem FieldRun.public {b : Authority} {sk' : Vector UInt8 32} {s' u' t' : Cpu} {events' : List Access}
    (one : FieldRun a l base state work x sk i e part s u t events)
    (two : FieldRun b l base state work x sk' i e part s' u' t' events') :
    events = events' := by
  apply field_trace one.entry two.entry _ one.done two.done
  have size (m : Cpu) (key : Vector UInt8 32)
      (p : FieldPosition state work x key i e part m) :
      (length m).toNat = (part.contents e).length :=
    p.size.trans (p.table.part p.iteration part).1
  refine ⟨one.target.trans two.target.symm,one.pos.cursor.trans two.pos.cursor.symm,
    one.pos.source.trans two.pos.source.symm,BitVec.eq_of_toNat_eq
      ((size _ _ one.pos).trans (size _ _ two.pos).symm),?_,one.stack.trans two.stack.symm,
      one.back.trans two.back.symm⟩
  rw [part_bytes part one.pos.table one.pos.iteration one.pos.source one.pos.size,
    part_bytes part two.pos.table two.pos.iteration two.pos.source two.pos.size]

end Discv5.RecordBuild.X86_64
