import ImportedProofs.Discv5RandomX86_64.Fetch
import ImportedProofs.Discv5RandomX86_64.Clamp
import ImportedProofs.Discv5HashX86_64.Peer

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Discv5.Hash.X86_64 (LocallySupported wrapper_effect)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def selectSize : Instr := ⟨.cmov .b .q .rcx (.reg .r12),4⟩

def accesses (i : Instr) (s : Cpu) : Option (List DataAccess) :=
  if i = selectSize then some [] else Discv5.Hash.X86_64.accesses i s

def Supported (i : Instr) : Prop := LocallySupported i ∨ i = selectSize

theorem access_mem (i : Instr) (s : Cpu) (m : Mem) :
    accesses i {s with mem := m} = accesses i s := by
  unfold accesses
  split
  · rfl
  · exact Discv5.Hash.X86_64.accesses_agree i s m

theorem effect_of (i : Instr) (s : Cpu) (m : Mem) (data : List DataAccess)
    (supported : Supported i) (live : s.ms = none) (forward : s.flags.df = false)
    (seen : accesses i s = some data) (same : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect,
      (∀ p, effect.touches p → ObservedByte data true p) ∧
      (X86.step i s).mem = effect.apply s.mem ∧
      X86.step i {s with mem := m} = {X86.step i s with mem := effect.apply m} := by
  by_cases select : i = selectSize
  · subst i
    refine ⟨.none, fun _ h => False.elim h, ?_, ?_⟩
    · rw [selectSize, choose_size s live]
      rfl
    · rw [selectSize, choose_size s live, choose_size _ (by exact live)]
      rfl
  · exact wrapper_effect (supported.resolve_right select) live forward
      (by simpa [accesses, select] using seen) same

theorem fetch_mem {base d s i} (found : fetch base d s = some i) (m : Mem)
    (same : ∀ p, DataByte ⟨false,s.rip,i.len⟩ p → m.read p = s.mem.read p) :
    fetch base d {s with mem := m} = some i := by
  unfold fetch at found ⊢
  obtain ⟨u,hGuard,h⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨inst,hDecode,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hCheck,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w,hBytes,hReturn⟩ := Option.bind_eq_some_iff.mp h
  have eq : inst = i := Option.some.inj hReturn
  subst inst
  refine Option.bind_eq_some_iff.mpr ⟨u,hGuard,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨i,hDecode,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨v,hCheck,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨w,?_,hReturn⟩
  have original : ((List.range i.len).all fun j =>
      s.mem.read (s.rip + BitVec.ofNat 64 j) ==
        (image d)[(s.rip-base).toNat+j]!.toBitVec) = true := by
    by_contra bad
    simp only [guard, bad, if_false] at hBytes
    cases hBytes
  have checked : ((List.range i.len).all fun j =>
      m.read (s.rip + BitVec.ofNat 64 j) ==
        (image d)[(s.rip-base).toNat+j]!.toBitVec) = true := by
    rw [List.all_eq_true] at original ⊢
    intro j range
    rw [same _ ⟨j,List.mem_range.mp range,rfl⟩]
    exact original j range
  cases w
  change guard (_ = true) = some ()
  rw [checked]
  rfl

inductive Path (base : Val) (d : UInt32) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path base d s [] s
  | cons {s out : Cpu} {i : Instr} {events : List Event} {data : List DataAccess} :
      s.ms = none → s.flags.df = false → Supported i →
      fetch base d s = some i → accesses i s = some data →
      Path base d (X86.step i s) events out → Path base d s ((s.rip,i,data) :: events) out

theorem Path.append {base d s mid out before after}
    (a : Path base d s before mid) (b : Path base d mid after out) :
    Path base d s (before ++ after) out := by
  induction a with
  | nil => exact b
  | cons live df supported fetch data _ ih => exact .cons live df supported fetch data (ih b)

def Audited (scope : BorrowScope) (trace : List Event) : Prop :=
  ∀ e ∈ trace, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)

inductive Schedule (base : Val) (d : UInt32) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : Schedule base d env tick s [] s
  | cons {tick : Nat} {s next out : Cpu} {i : Instr} {data : List DataAccess} {events : List Event} :
      s.ms = none →
      fetch base d {s with mem := env.memory tick s} = some i →
      X86.step i {s with mem := env.memory tick s} = next →
      accesses i {s with mem := env.memory tick s} = some data →
      (∀ p, ¬ObservedByte data true p → next.mem.read p = (env.memory tick s).read p) →
      ¬DataRace (ReportedAccess s.rip i data) (env.event tick s) →
      Schedule base d env (tick+1) next events out →
      Schedule base d env tick s ((s.rip,i,data) :: events) out

theorem Path.scheduled {base d s out events} (path : Path base d s events out)
    {scope : BorrowScope} (env : Environment scope) (owned : Audited scope events)
    (tick : Nat) (initial : Mem) (same : KeepsBorrowed scope s.mem.read initial.read) :
    ∃ final, Schedule base d env tick {s with mem := initial} events {out with mem := final} ∧
      KeepsBorrowed scope out.mem.read final.read := by
  induction path generalizing tick initial with
  | nil => exact ⟨initial,.nil _ _,same⟩
  | @cons s out i events data live df supported fetched seen _ ih =>
    let actual := {s with mem := initial}
    let peer := env.memory tick actual
    have cells : KeepsBorrowed scope s.mem.read peer.read := same.trans (env.keeps tick actual)
    have grant := owned _ List.mem_cons_self
    have fetchedAgain := fetch_mem fetched peer (fun p atCode => cells _ (grant.1 p (.inl atCode)))
    obtain ⟨effect,writes,after,steps⟩ := effect_of i s peer data supported live df seen
      (fun p read => cells _ (grant.1 p (.inr read)))
    have agreement : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply peer).read := by
      rw [after]
      exact effect.keeps cells
    obtain ⟨final,rest,kept⟩ := ih
      (fun e member => owned e (List.mem_cons_of_mem _ member)) (tick+1) _ agreement
    exact ⟨final, .cons live fetchedAgain steps ((access_mem i s peer).trans seen)
      (fun p external => effect.frame peer p (fun inside => external (writes p inside)))
      (borrow_accesses_race_free _ _ _ grant (env.permitted tick actual)) rest, kept⟩

end Discv5.Random.X86_64
