import ImportedProofs.Secp256k1Sign.RecordRoundRISCV64

namespace Discv5.RecordBuild.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite fetchGranules)
open Discv5.Copy.RISCV64 (Placement)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {layout layout' : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
  {initial initial' s t s' t' : CPU} {entered entered' m u m' u' a b c a' b' c' : RegisterMachine}
  {x : Input} {sk sk' : Vector UInt8 32} {i tick tick' : Nat} {e : EntrySet.Entry}
  {policy : Policy layout p} {policy' : Policy layout' p} {part : Part}
  {ev ev' : List RLPBytes.RISCV64.Access} {peers : List (Option (PeerWrite layout p.ordinary))}
  {peer : Option (PeerWrite layout p.ordinary)} {peers' : List (Option (PeerWrite layout' p.ordinary))}
  {peer' : Option (PeerWrite layout' p.ordinary)}

theorem gate_events (l : LinkLayout) (s : CPU) :
    wrapperObservations s (slice l 19 2) =
      fetchGranules s.pc 4 ++ [.read (s.reg 9 + 496) .double] ++ fetchGranules (s.pc + 4) 4 := by
  have raw : wrapperObservations s (slice l 19 2) = fetchGranules s.pc 4 ++ [.read (s.reg 9 + 496) .double] ++ ((fetchGranules (s.pc + 4) 4 ++ []) ++ []) := by cases l <;> rfl
  simpa only [List.append_nil] using raw

theorem locate_events (l : LinkLayout) (s : CPU) :
    wrapperObservations s (slice l 21 4) =
      fetchGranules s.pc 4 ++ (fetchGranules (s.pc + 4) 4 ++
      (fetchGranules (s.pc + 4 + 4) 4 ++ fetchGranules (s.pc + 4 + 4 + 4) 4)) := by
  have raw : wrapperObservations s (slice l 21 4) = (fetchGranules s.pc 4 ++ []) ++ ((fetchGranules (s.pc + 4) 4 ++ []) ++
      ((fetchGranules (s.pc + 4 + 4) 4 ++ []) ++ ((fetchGranules (s.pc + 4 + 4 + 4) 4 ++ []) ++ []))) := by cases l <;> rfl
  simpa only [List.append_nil] using raw

theorem advance_events (l : LinkLayout) (s : CPU) :
    wrapperObservations s (slice l 31 2) = fetchGranules s.pc 2 ++ fetchGranules (s.pc + 2) 2 := by
  have raw : wrapperObservations s (slice l 31 2) = (fetchGranules s.pc 2 ++ []) ++ ((fetchGranules (s.pc + 2) 2 ++ []) ++ []) := by cases l <;> rfl
  simpa only [List.append_nil] using raw

theorem setup_events (l : LinkLayout) (part : Part) (s : CPU) :
    setupEvents l part s = (fetchGranules s.pc 4 ++ (fetchGranules (s.pc + 4) 4 ++
      [.read (part.sizeAddress (s.reg 20)) .byte])) ++ fetches part.edge l (linkedAddress l) := by
  rw [setupEvents,scalar_observations s (args_decode l part).1 (by cases l <;> cases part <;> rfl)]
  simp (config := {decide := true}) [scalarTrace,args,Op.accesses,Instruction.step,
    CPU.advance,CPU.put,CPU.reg,Part.sizeAddress,List.append_assoc]

theorem FieldRun.public
    (left : FieldRun layout p l initial entered state work x sk i e part s m peers peer policy tick a b c ev t)
    (right : FieldRun layout' p l initial' entered' state work x sk' i e part s' m' peers' peer' policy' tick' a' b' c' ev' t') :
    setupEvents l part s = setupEvents l part s' ∧ ev = ev' := by
  constructor
  · rw [setup_events,setup_events,left.pc,right.pc,left.slot,right.slot]
  apply field_trace (left.pos.entry left.loan left.view.ram) (right.pos.entry right.loan right.view.ram)
    _ left.serial.choose_spec.1 right.serial.choose_spec.1
  refine ⟨left.pos.cursor.trans right.pos.cursor.symm,left.pos.ptr.trans right.pos.ptr.symm,
    BitVec.eq_of_toNat_eq ?_,(left.pos.bytes left.loan left.view.ram).trans
      (right.pos.bytes right.loan right.view.ram).symm,left.back.trans right.back.symm,left.stack.trans right.stack.symm⟩
  exact (left.pos.size.trans (left.pos.table.part left.pos.iteration part).1).trans
    (right.pos.size.trans (right.pos.table.part right.pos.iteration part).1).symm

theorem Round.public {r r' : RoundEvents}
    (one : Round layout p l initial entered state work x sk i e policy tick s m r t u)
    (two : Round layout' p l initial' entered' state work x sk' i e policy' tick' s' m' r' t' u') : r = r' := by
  cases one with
  | pair start pc _ _ first second _ =>
    cases two with
    | pair start' pc' _ _ key value _ =>
      rw [gate_events,gate_events,start.atPC,start'.atPC,start.stateReg,start'.stateReg,
        locate_events,locate_events,pc,pc',(first.public key).1,(first.public key).2,
        (second.public value).1,(second.public value).2,advance_events,advance_events,
        second.next.atPC,value.next.atPC]

theorem Rounds.public {r r' : List RoundEvents}
    (one : Rounds layout p l initial entered state work x sk policy tick s m i r t u)
    (two : Rounds layout' p l initial' entered' state work x sk' policy' tick' s' m' i r' t' u') : r = r' := by
  induction one generalizing r' t' u' with
  | zero => cases two; rfl
  | succ prev it run ih =>
    cases two with
    | succ right it' step =>
      have eq := Option.some.inj (it.present.symm.trans it'.present)
      cases eq
      rw [ih right,run.public step]

end Discv5.RecordBuild.RISCV64
