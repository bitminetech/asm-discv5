import ImportedProofs.Secp256k1Sign.RecordRoundX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.RLPBytes.X86_64 (Access Authority)

set_option maxRecDepth 26000
set_option maxHeartbeats 2200000

variable {base state work : Val} {l : LinkLayout} {x : Input} {i : Nat} {e : EntrySet.Entry}
  {sk sk' : Vector UInt8 32} {part : Part} {s u t s' u' t' : Cpu}
  {events events' : List Access} {auth other : Authority}

theorem gate_events (live : s.ms = none) :
    parentTrace gate s =
      [(s.rip,compareCount,[⟨false,s.regs.rbx + 496,8⟩]),
       (s.rip + 7,⟨.jcc .ae 51,2⟩,[])] := by
  rw [gate,parentTrace,compare_effect live]
  change (s.rip,compareCount,[(⟨false,s.regs.rbx + 0#64 + 496,8⟩ : Crypto.ARM64.Imported.DataAccess)]) :: _ = _
  rw [BitVec.add_zero]
  rfl

theorem locate_events (live : s.ms = none) :
    parentTrace locate s =
      [(s.rip,scaleSlot,[]),
       (s.rip + 4,⟨.lea .q .r13 {base := some .rbx,index := some .rcx,disp := 504},8⟩,[])] := by
  rw [locate,parentTrace,step_imulr .q .rcx (.reg .r12) (some 96) live (by decide) rfl]
  rfl

theorem advance_events (live : s.ms = none) :
    parentTrace advance s =
      [(s.rip,⟨.un .inc .q (.reg .r12),3⟩,[]),(s.rip + 3,⟨.jmp (.rel (-60)),2⟩,[])] := by
  rw [advance,parentTrace,step_inc_reg .q .r12 live]
  rfl

theorem FieldRun.setup (run : FieldRun auth l base state work x sk i e part s u t events) :
    let pc := base + BitVec.ofNat 64 (argsOffset part)
    setupEvents l part s =
      [(pc,move .rdi .rax,[]),
       (pc + 3,⟨.lea .q .rsi (fromReg .r13 (BitVec.ofNat 64 part.offset)),4⟩,[]),
       (pc + 3 + 4,⟨.movx .zero .d .b .rdx (.mem (fromReg .r13 (BitVec.ofNat 64 part.metadata))),5⟩,
         [⟨false,part.sizeAddress (location state i),1⟩]),
       (base + BitVec.ofNat 64 (site part.edge),branch part.edge l,[⟨true,work - 8#64,8⟩])] := by
  let r := execute (args part) s
  have prep := field_args part s run.live
  have sp := prep.stack.trans run.sp
  rw [setupEvents,args,List.cons_append,List.cons_append,List.cons_append,List.nil_append,
    parentTrace,parentTrace,parentTrace]
  change _ :: _ :: _ :: [(r.rip,branch part.edge l,[(⟨true,r.regs.rsp - 8#64,8⟩ : Crypto.ARM64.Imported.DataAccess)])] = _
  rw [run.atCall,sp,move_effect _ .rdi .rax run.live,step_lea .q .rsi _ (by exact run.live) rfl]
  dsimp only
  rw [← run.pc,← run.slot,Part.sizeAddress]
  have h : ∀ p : Val, s.regs.r13 + 0#64 + p = s.regs.r13 + p := by intro p;rw [BitVec.add_zero]
  rw [← h]
  rfl

theorem Round.public {a b : RoundEvents}
    (one : Round auth l base state work x sk i e s a t)
    (two : Round other l base state work x sk' i e s' b t') : a = b := by
  cases one with
  | pair start pc key value =>
    cases two with
    | pair start' pc' k v =>
      have live := Crypto.Poly1305.X86_64.execute_live_before locate (execute gate s) key.live
      have live' := Crypto.Poly1305.X86_64.execute_live_before locate (execute gate s') k.live
      rw [key.setup,k.setup,key.public k,value.setup,v.setup,value.public v,
        advance_events value.next.live,advance_events v.next.live,value.next.atPC,v.next.atPC,
        gate_events start.live,gate_events start'.live,locate_events live,locate_events live',
        start.atPC,start'.atPC,start.stateReg,start'.stateReg,pc,pc']

theorem Rounds.public {a b : List RoundEvents}
    (one : Rounds auth l base state work x sk s i a t)
    (two : Rounds other l base state work x sk' s' i b t') : a = b := by
  induction one generalizing b t' with
  | zero => cases two; rfl
  | succ prev it run ih =>
    cases two with
    | succ right it' step =>
      have eq := Option.some.inj (it.present.symm.trans it'.present)
      cases eq
      rw [ih right,run.public step]

end Discv5.RecordBuild.X86_64
