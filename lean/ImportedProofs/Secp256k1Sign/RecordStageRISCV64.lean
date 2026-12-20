import ImportedProofs.Secp256k1Sign.RecordInterleaveRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects PeerWrite projectedCPU)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPBytes.RISCV64 (Entry inputValue link)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 36000
set_option maxHeartbeats 2500000

structure Head (layout : TranslatedMemory) (p : Placement) (l : LinkLayout) (initial : CPU)
    (entered : RegisterMachine) (state work : Addr) (x : Input) (sk : Vector UInt8 32)
    (i : Nat) (pc : Addr) (buf : Bytes) (s : CPU) (m : RegisterMachine) : Prop where
  ready : Ready layout p l initial entered s m
  atPC : s.pc = pc
  stack : s.reg 2 = work - 112
  table : StateInput s.mem state x sk
  cursor : s.reg 10 = work + BitVec.ofNat 64 buf.length
  stateReg : s.reg 9 = state
  index : s.reg 19 = BitVec.ofNat 64 i
  prior : Buffer s.mem work buf

structure FieldRun (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (initial : CPU) (entered : RegisterMachine) (state work : Addr)
    (x : Input) (sk : Vector UInt8 32) (i : Nat) (e : EntrySet.Entry) (part : Part)
    (s : CPU) (m : RegisterMachine) (peers : List (Option (PeerWrite layout p.ordinary)))
    (peer : Option (PeerWrite layout p.ordinary))
    (policy : Policy layout p) (tick : Nat) (mid u v : RegisterMachine)
    (events : List RLPBytes.RISCV64.Access) (t : CPU) : Prop where
  pc : s.pc = linkedAddress l + BitVec.ofNat 64 (argsOffset part)
  slot : s.reg 20 = location state i
  steps : Setup layout p l part s m peers peer mid u
  loan : FieldWindow layout p (bytePC l) state work u
  pos : FieldPosition state work x sk i e part u (fieldCall l part s).mem
  view : VirtualState layout u (fieldCall l part s)
  stack : u.regs.get? .x2 = some (work - 112)
  back : link u = resume l part
  serial : ∃ last, EncodedField p (bytePC l) (part.contents e) u last events ∧
    v = Reseed.RISCV64.applyHistory (during policy tick events.length).reverse last
  actual : RLPBytes.RISCV64.Scheduled.Interleaved layout p.ordinary p (bytePC l) u
    (during policy tick events.length) events v
  effects : NativeEffects m v
  next : Head layout p l initial entered state work x sk i (resume l part)
    (part.prefix x i e ++ field (part.contents e)) t v
  kept : t.reg 20 = location state i
  memory : t.mem = s.mem.writeBytes (work + BitVec.ofNat 64 (part.prefix x i e).length)
    (RecordBuild.field (part.contents e))

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work pc : Addr}
  {initial s t : CPU} {entered m mid u v : RegisterMachine} {x : Input} {sk : Vector UInt8 32}
  {i : Nat} {e : EntrySet.Entry} {part : Part} {buf : Bytes}
  {events : List RLPBytes.RISCV64.Access} {peers : List (Option (PeerWrite layout p.ordinary))}
  {peer : Option (PeerWrite layout p.ordinary)}

theorem Head.keep (h : Head layout p l initial entered state work x sk i pc buf s m)
    (ready : Ready layout p l initial entered t u) (kept : Stable s t)
    {pc' : Addr} {j : Nat} (ip : t.pc = pc') (idx : t.reg 19 = BitVec.ofNat 64 j) :
    Head layout p l initial entered state work x sk j pc' buf t u := by
  refine ⟨ready,ip,kept.stack.trans h.stack,?_,kept.cursor.trans h.cursor,
    kept.stateReg.trans h.stateReg,idx,?_⟩
  · rw [kept.memory];exact h.table
  · rw [kept.memory];exact h.prior

theorem Head.field (it : Iteration x i e)
    (os : LoopPlatform layout p l state work initial entered)
    (start : Head layout p l initial entered state work x sk i
      (linkedAddress l + BitVec.ofNat 64 (argsOffset part)) (part.prefix x i e) s m)
    (slot : s.reg 20 = location state i)
    (schedule : List (Option (PeerWrite layout p.ordinary))) (ticks : schedule.length = (argsBlock l part).length)
    (atCall : Option (PeerWrite layout p.ordinary))
    (seen : ObservedWork layout work) (policy : Policy layout p) (tick : Nat) :
    ∃ a b c trace r, FieldRun layout p l initial entered state work x sk i e part s m schedule atCall policy tick
      a b c trace r := by
  obtain ⟨a,b,setup,ready⟩ := start.ready.setup os start.atPC it slot schedule ticks atCall
  have args := field_args l part s
  have pos := args.position ready.view start.table it slot start.cursor start.prior
  have loan := os.toLoopGrant.window pos ready.view args start.atPC start.stack ready.bytes
    (os.native _ ready.sys ready.ram)
  obtain ⟨c,trace,done,ram,table,prior,_⟩ := pos.run loan ready.view.ram
  have entry := pos.entry loan ready.view.ram
  obtain ⟨view,pc,sys,effects,frame⟩ := done.returns entry ready.view ram
  have stack := ready.view.regs.gprs 2
  have ret := ready.view.regs.gprs 1
  rw [show readGpr b 2 = (b.regs.get? .x2).map id from rfl, Option.map_id, id_eq,
    args.stack,start.stack] at stack
  rw [show readGpr b 1 = (b.regs.get? .x1).map id from rfl, Option.map_id, id_eq,
    args.link,start.atPC] at ret
  have back : link b = resume l part := by rw [link,ret];rfl
  have fit := (it.part part).2.1
  let after := (fieldCall l part s).mem.writeBytes (work + BitVec.ofNat 64 (part.prefix x i e).length)
    (RecordBuild.field (part.contents e))
  have next : Ready layout p l initial entered (projectedCPU c after) c :=
    ready.write os view sys frame (off := (part.prefix x i e).length)
      (bs := RecordBuild.field (part.contents e)) (by omega) rfl
  obtain ⟨sp,ptr,index,loc,cur⟩ := done.registers ready.view.regs after
  have auth := pos.authority os seen loan ready.view
  obtain ⟨_,actual⟩ := byte_schedule entry auth done.run _ (during_length policy tick _)
  let history := (during policy tick trace.length).reverse
  have resumed := next.history os history
  refine ⟨a,b,_,trace,_,start.atPC,slot,setup,loan,pos,ready.view,stack,back,⟨c,done,rfl⟩,actual,
    setup.effects.trans (effects.trans (history_effects (p := p) history c)),⟨resumed,pc.trans back,sp.trans (args.stack.trans start.stack),table,?_,
    ptr.trans (args.state.trans start.stateReg),index.trans (args.index.trans start.index),prior⟩,
    loc.trans (args.slot.trans slot),?_⟩
  · rw [cur,args.pointer,start.cursor,List.length_append,BitVec.ofNat_add,BitVec.add_assoc]
  · change after = _
    unfold after
    rw [args.memory]

theorem FieldRun.bound {policy : Policy layout p} {tick : Nat}
    (run : FieldRun layout p l initial entered state work x sk i e part s m
    peers peer policy tick mid u v events t) :
    events.length ≤ 79 + 7 * (part.contents e).length := by
  have count := run.pos.size.trans (run.pos.table.part run.pos.iteration part).1
  exact count ▸ run.serial.choose_spec.1.bound

end Discv5.RecordBuild.RISCV64
