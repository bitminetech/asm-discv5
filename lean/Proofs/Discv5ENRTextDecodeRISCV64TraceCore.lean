import Proofs.Discv5ENRTextDecodeRISCV64Stack

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

structure PublicAccess where
  pc : Address
  width : Nat
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def observeAddress (s : Machine) (rs : regidx) (imm : BitVec 12) (width : Nat) :
    Option (Address × Nat) :=
  match (rX_bits rs).run s with
  | .ok value _ => some (value + imm.signExtend 64,width)
  | .error .. => none

def fetchGranules (event : PublicAccess) : List (Address × Nat) :=
  if event.pc.toNat % 4 = 0 then [(event.pc,4)]
  else if event.width = 2 then [(event.pc,2)]
  else [(event.pc,2),(event.pc+2#64,2)]

def scalarAccess (s : Machine) (pc : Address) (width : Nat) : instruction → PublicAccess
  | .LOAD (imm,rs,_,_,bytes) => ⟨pc,width,observeAddress s rs imm bytes,none⟩
  | .STORE (imm,_,rs,bytes) => ⟨pc,width,none,observeAddress s rs imm bytes⟩
  | _ => ⟨pc,width,none,none⟩

def observedScalar (i : instruction) : instruction :=
  match expand i with
  | some (.ExecuteAs scalar) => scalar
  | _ => i

def observeFetched (s : Machine) (pc : Address) : Option PublicAccess :=
  match (fetch ()).run s with
  | .ok (.F_RVC word) after =>
    match (encdec_compressed_backwards word).run after with
    | .ok instruction ready => some (scalarAccess ready pc 2 (observedScalar instruction))
    | .error .. => none
  | .ok (.F_Base word) after =>
    match (encdec_backwards word).run after with
    | .ok instruction ready => some (scalarAccess ready pc 4 (observedScalar instruction))
    | .error .. => none
  | _ => none

private def baseExpansionAbsent (j : Fin 144) : Bool :=
  match (siteAt j).encoding with
  | .base _ => (expand (siteAt j).instr).isNone
  | _ => true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem base_expansion_absent : ∀ j : Fin 144, baseExpansionAbsent j = true := by
  decide +kernel

theorem observe_site {p : Placement} {s : Machine} {base pc : Address} {site : Site}
    (boundary : ExecutionBoundary p s base) (member : site ∈ sites)
    (location : pc = base + BitVec.ofNat 64 site.offset)
    (atPC : s.regs.get? .PC = some pc) :
    observeFetched s pc = some (scalarAccess s pc site.encoding.width site.scalar) := by
  have fetched := actual_fetch boundary.fetch member boundary.loaded (location ▸ atPC)
  have decoded := decoded_with_extensions s boundary.fetch.compressed boundary.multiply boundary.zmmul boundary.landingPads member
  have scalar := scalar_at member
  unfold observeFetched
  rw [fetched]
  cases enc : site.encoding with
  | compressed =>
    rw [enc] at decoded scalar
    simp only [Encoding.fetchResult,Encoding.width,Encoding.decode] at decoded ⊢
    rw [decoded]
    simp [observedScalar,scalar]
  | base =>
    rw [enc] at decoded scalar
    have expandNone : ∀ i ∈ sites, (∃ word, i.encoding = .base word) → expand i.instr = none := by
      intro i hi
      have bridge (j : Fin 144) :
          (∃ word, (siteAt j).encoding = .base word) → expand (siteAt j).instr = none := by
        rintro ⟨word,e⟩
        have result := base_expansion_absent j
        unfold baseExpansionAbsent at result
        rw [e] at result
        exact Option.isNone_iff_eq_none.mp result
      obtain ⟨index,inside,found⟩ := List.mem_iff_getElem.mp hi
      exact found ▸ bridge ⟨index,inside⟩
    have no := expandNone site member ⟨_,enc⟩
    simp only [Encoding.fetchResult,Encoding.width,Encoding.decode] at decoded ⊢
    rw [decoded]
    have equal : site.instr = site.scalar := scalar
    dsimp only
    unfold observedScalar
    rw [no,equal]

inductive ObservedSteps (base : Address) : Machine → List PublicAccess → Machine → Prop where
  | done (s : Machine) : ObservedSteps base s [] s
  | snoc {s t u : Machine} {ev : PublicAccess} {events : List PublicAccess} :
      ObservedSteps base s events t → t.regs.get? .PC = some ev.pc →
      (textRegion base).Contains ev.pc → observeFetched t ev.pc = some ev →
      retireFetched.run t = .ok true u → ObservedSteps base s (events ++ [ev]) u

theorem monitored_of_native {base pc : Address} {s t : Machine}
    (atPC : s.regs.get? .PC = some pc) (inside : (textRegion base).Contains pc)
    (native : retireFetched.run s = .ok true t) :
    (retireWithin base).run s = .ok true t := by
  have within : base.toNat ≤ pc.toNat ∧ pc.toNat < base.toNat + 440 := inside
  unfold EStateM.run retireWithin
  rw [atPC]
  dsimp only
  rw [if_pos within]
  exact native

theorem ObservedSteps.monitored {base : Address} {s t : Machine} {events : List PublicAccess}
    (observed : ObservedSteps base s events t) : RunsFor base events.length s t := by
  induction observed with
  | done => exact .done s
  | snoc _ atPC inside _ native ih =>
    simpa only [List.length_append,List.length_cons,List.length_nil] using
      RunsFor.snoc ih (monitored_of_native atPC inside native)

def instructionWidth (offset : Nat) : Nat :=
  ((sites.find? (fun site => site.offset == offset)).map (fun site => site.encoding.width)).getD 0

def pcEvent (base : Address) (offset : Nat) : PublicAccess :=
  ⟨base + BitVec.ofNat 64 offset,instructionWidth offset,none,none⟩

def dataReadEvent (base : Address) (offset : Nat) (address : Address) (width : Nat) : PublicAccess :=
  {pcEvent base offset with read := some (address,width)}

def dataWriteEvent (base : Address) (offset : Nat) (address : Address) (width : Nat) : PublicAccess :=
  {pcEvent base offset with write := some (address,width)}

def pcEvents (base : Address) (offsets : List Nat) : List PublicAccess :=
  offsets.map (pcEvent base)

theorem RunsFor.deterministic {base : Address} {s a b : Machine} {n : Nat}
    (left : RunsFor base n s a) (right : RunsFor base n s b) : a = b := by
  induction left generalizing b with
  | done => cases right; rfl
  | snoc _ last ih =>
    cases right with
    | snoc other next =>
      have same := ih other
      cases same
      rw [last] at next
      exact EStateM.Result.ok.inj next |>.2

end Discv5.ENRTextDecode.RISCV64
