import ImportedProofs.Secp256k1Sign.RecordStageRISCV64

namespace Discv5.RecordBuild.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory NativeEffects PeerWrite)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 2600000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
  {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {sk : Vector UInt8 32}
  {i tick : Nat} {e : EntrySet.Entry} {policy : Policy layout p}

def window (plan : Policy layout p) (start : Nat) (code : List Site) :=
  (List.range code.length).map fun j => plan (start+j)

theorem window_length (plan : Policy layout p) (start : Nat) (code : List Site) :
    (window plan start code).length = code.length := by simp [window]

def setupEvents (l : LinkLayout) (part : Part) (s : CPU) :=
  wrapperObservations s (argsBlock l part) ++ fetches part.edge l (linkedAddress l)

structure RoundEvents where
  test : List Access
  offset : List Access
  setupKey : List Access
  key : List RLPBytes.RISCV64.Access
  setupValue : List Access
  value : List RLPBytes.RISCV64.Access
  step : List Access

def RoundEvents.ticks (r : RoundEvents) :=
  2 + 4 + 3 + r.key.length + 3 + r.value.length + 2

abbrev Segment (layout : TranslatedMemory) (p : Placement) (l : LinkLayout) (policy : Policy layout p)
    (tick : Nat) (s : CPU) (code : List Site) (m u : RegisterMachine) :=
  ScheduledLocal layout p.ordinary l (linkedAddress l) m (window policy tick code) code
    (wrapperObservations s code) u

inductive Round (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (initial : CPU) (entered : RegisterMachine) (state work : Addr) (x : Input) (sk : Vector UInt8 32)
    (i : Nat) (e : EntrySet.Entry) (policy : Policy layout p) (tick : Nat) :
    CPU → RegisterMachine → RoundEvents → CPU → RegisterMachine → Prop where
  | pair {s b d : CPU} {m g a k h r v w z u : RegisterMachine} {key value : List RLPBytes.RISCV64.Access}
      (start : Head layout p l initial entered state work x sk i (linkedAddress l + 0x2a) (prefixBytes x i) s m)
      (test : (execute gate s).pc = linkedAddress l + 0x32)
      (check : Segment layout p l policy tick s (slice l 19 2) m g)
      (loc : Segment layout p l policy (tick+2) (execute gate s) (slice l 21 4) g a)
      (first : FieldRun layout p l initial entered state work x sk i e .key (execute locate (execute gate s)) a
        (window policy (tick+6) (argsBlock l .key)) (policy (tick+8)) policy (tick+9) k h r key b)
      (second : FieldRun layout p l initial entered state work x sk i e .value b r
        (window policy (tick+9+key.length) (argsBlock l .value)) (policy (tick+11+key.length)) policy (tick+12+key.length) v w z value d)
      (step : Segment layout p l policy (tick+12+key.length+value.length) d (slice l 31 2) z u) :
      Round layout p l initial entered state work x sk i e policy tick s m
        ⟨wrapperObservations s (slice l 19 2),wrapperObservations (execute gate s) (slice l 21 4),
        setupEvents l .key (execute locate (execute gate s)),key,setupEvents l .value b,value,
        wrapperObservations d (slice l 31 2)⟩ (execute advance d) u

theorem Head.round
    (start : Head layout p l initial entered state work x sk i (linkedAddress l + 0x2a) (prefixBytes x i) s m)
    (os : LoopPlatform layout p l state work initial entered) (seen : ObservedWork layout work) (it : Iteration x i e)
    (plan : Policy layout p) (base : Nat) :
    ∃ events t u, Round layout p l initial entered state work x sk i e plan base s m events t u ∧
      Head layout p l initial entered state work x sk (i+1) (linkedAddress l + 0x2a) (prefixBytes x (i+1)) t u := by
  have inside := (List.getElem?_eq_some_iff.mp it.present).choose
  have small : x.entries.length ≤ 16 := start.table.valid.1
  obtain ⟨one,stable,idx,test⟩ := gate_effect start.ready.caller start.atPC start.table start.stateReg
    start.index (by omega) (os.word _ start.ready.perms)
  rw [if_neg (by omega : i ≠ x.entries.length)] at test
  obtain ⟨g,check,ready,_⟩ := start.ready.linear os one stable.memory _ (window_length plan base _)
  have cur := start.keep ready stable test (idx.trans start.index)
  obtain ⟨two,kept,index,pc,slot⟩ := locate_effect ready.caller cur.atPC cur.stateReg cur.index (by omega)
  obtain ⟨a,loc,next,_⟩ := ready.linear os two kept.memory _ (window_length plan (base+2) _)
  have k := cur.keep next kept pc (index.trans cur.index)
  obtain ⟨_,_,r,key,b,first⟩ := Head.field (part := .key) it os k slot _
    (window_length plan (base+6) _) (plan (base+8)) seen plan (base+9)
  have valuePC : resume l .key = linkedAddress l + BitVec.ofNat 64 (argsOffset .value) := by
    rw [resume,BitVec.add_assoc];rfl
  have atValue := first.next
  rw [valuePC] at atValue
  obtain ⟨_,_,z,value,d,second⟩ := Head.field (part := .value) it os atValue first.kept _
    (window_length plan (base+9+key.length) _) (plan (base+11+key.length)) seen plan (base+12+key.length)
  obtain ⟨three,stay,back,inc⟩ := advance_effect second.next.ready.caller (by rw [second.next.atPC,resume,BitVec.add_assoc];rfl) second.next.index
  obtain ⟨u,step,last,_⟩ := second.next.ready.linear os three stay.memory _
    (window_length plan (base+12+key.length+value.length) _)
  refine ⟨_,_,u,.pair start test check loc first second step,?_⟩
  rw [it.cursor]
  exact second.next.keep last stay back inc

theorem Round.bound {events : RoundEvents}
    (run : Round layout p l initial entered state work x sk i e policy tick s m events t u) :
    events.ticks ≤ 732 ∧ NativeEffects m u := by
  cases run with
  | @pair _ _ _ _ _ _ _ _ _ _ _ _ key value start test check loc first second step =>
    have kb : key.length ≤ 79 + 7 * e.key.length := first.bound
    have vb : value.length ≤ 79 + 7 * e.value.length := second.bound
    have it := first.pos.iteration
    have k := it.keyLength.2
    have v := it.valueLength
    exact ⟨by simp only [RoundEvents.ticks]; omega, check.nativeEffects.trans (loc.nativeEffects.trans
      (first.effects.trans (second.effects.trans step.nativeEffects)))⟩


def roundTicks (h : List RoundEvents) := (h.map RoundEvents.ticks).sum

inductive Rounds (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (initial : CPU) (entered : RegisterMachine) (state work : Addr) (x : Input) (sk : Vector UInt8 32)
    (policy : Policy layout p) (tick : Nat) (start : CPU) (m : RegisterMachine) :
    Nat → List RoundEvents → CPU → RegisterMachine → Prop where
  | zero : Rounds layout p l initial entered state work x sk policy tick start m 0 [] start m
  | succ {j e history s q events t r}
      (prev : Rounds layout p l initial entered state work x sk policy tick start m j history s q)
      (it : Iteration x j e)
      (one : Round layout p l initial entered state work x sk j e policy (tick+roundTicks history) s q events t r) :
      Rounds layout p l initial entered state work x sk policy tick start m (j+1) (history ++ [events]) t r

theorem encode_fields
    (start : Head layout p l initial entered state work x sk 0 (linkedAddress l + 0x2a) (prefixBytes x 0) s m)
    (os : LoopPlatform layout p l state work initial entered) (seen : ObservedWork layout work)
    (env : Policy layout p) (base : Nat) :
    ∃ history t q r, Rounds layout p l initial entered state work x sk env base s m x.entries.length history t q ∧
      Head layout p l initial entered state work x sk x.entries.length (linkedAddress l + 0x2a) (payload x) t q ∧
      Segment layout p l env (base+roundTicks history) t (slice l 19 2) q r ∧
      Head layout p l initial entered state work x sk x.entries.length (linkedAddress l + 0x5e) (payload x)
        (execute gate t) r := by
  have all := encode_loop start.table.valid (fun j buf =>
    ∃ history t q, Rounds layout p l initial entered state work x sk env base s m j history t q ∧
      Head layout p l initial entered state work x sk j (linkedAddress l + 0x2a) buf t q)
    (by rw [← prefix_zero]; exact ⟨[],s,m,.zero,start⟩)
    (by
      rintro j e it ⟨history,t,q,ran,head⟩
      obtain ⟨ev,v,r,step,next⟩ := head.round os seen it env (base+roundTicks history)
      rw [← it.cursor]
      exact ⟨_,v,r,.succ ran it step,next⟩)
  obtain ⟨history,t,q,ran,head⟩ := all
  obtain ⟨path,stable,idx,pc⟩ := gate_effect head.ready.caller head.atPC head.table head.stateReg
    head.index (Nat.le_refl _) (os.word _ head.ready.perms)
  rw [if_pos rfl] at pc
  obtain ⟨r,seg,ready,_⟩ := head.ready.linear os path stable.memory _
    (window_length env (base+roundTicks history) _)
  exact ⟨_,t,q,r,ran,head,seg,head.keep ready stable pc (idx.trans head.index)⟩

theorem Rounds.bound {history : List RoundEvents}
    (run : Rounds layout p l initial entered state work x sk policy tick s m i history t u) :
    history.length = i ∧ roundTicks history ≤ 732 * i ∧ NativeEffects m u := by
  induction run with
  | zero => exact ⟨rfl,Nat.le_refl _,.refl _⟩
  | succ prev it one ih =>
    obtain ⟨limit,eff⟩ := one.bound
    refine ⟨by simp only [List.length_append,List.length_singleton,ih.1],?_,ih.2.2.trans eff⟩
    have old := ih.2.1
    simp only [roundTicks,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at old ⊢
    omega

end Discv5.RecordBuild.RISCV64
