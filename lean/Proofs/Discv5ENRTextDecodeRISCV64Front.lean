import Proofs.Discv5ENRTextDecodeRISCV64InputFrame

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView)

def ingressState (p : Placement) (s : Machine) (base input output : Address) :=
  afterCountBranch p s base input output

def inputAddress (p : Placement) (s : Machine) (base input output : Address) :=
  textOffset p (ingressState p s base input output) input + input

def prefixStart (p : Placement) (s : Machine) (base input output : Address) :=
  let t := ingressState p s base input output
  afterTextAddress t base input (textOffset p t input)

def checkedPrefix (p : Placement) (s : Machine) (base input output : Address) (n : Nat) :=
  prefixChecked p (prefixStart p s base input output) base (inputAddress p s base input output) n

def prefixValid (p : Placement) (s : Machine) (base input output : Address) : Prop :=
  ∀ j < 4, octet p (prefixStart p s base input output) (inputAddress p s base input output) j = expectedPrefix j

def checkedBody (p : Placement) (s : Machine) (base input output : Address) :=
  afterBodyCheck (checkedPrefix p s base input output 4) base
    (inputAddress p s base input output) (countWord p s input)

def inputValid (p : Placement) (s : Machine) (base input output : Address) : Prop :=
  4 ≤ (countWord p s input).toNat ∧ prefixValid p s base input output ∧
    ((countWord p s input).toNat - 4) % 4 ≠ 1

local instance (p : Placement) (s : Machine) (base input output : Address) :
    Decidable (inputValid p s base input output) := Classical.propDecidable _

structure FrontGrant (p : Placement) (s : Machine) (base input output : Address) : Prop where
  ingress : IngressGrant p s base input output
  descriptor : 4 ≤ (countWord p s input).toNat → OffsetGrant p (ingressState p s base input output) base input
  octetGrants : 4 ≤ (countWord p s input).toNat → ∀ i : Fin 4,
    (∀ j < i.val, octet p (prefixStart p s base input output) (inputAddress p s base input output) j =
      expectedPrefix j) →
    PrefixGrant p (checkedPrefix p s base input output i.val) base (inputAddress p s base input output) i
  body : 4 ≤ (countWord p s input).toNat → prefixValid p s base input output →
    BodyGrant p (checkedPrefix p s base input output 4) base (inputAddress p s base input output) (countWord p s input)
  startScan : inputValid p s base input output → ExecutionBoundary p (checkedBody p s base input output) base

private theorem first_invalid_prefix (good : Nat → Prop) (missing : ¬ ∀ i < 4, good i) :
    ∃ j : Fin 4, (∀ k < j.val, good k) ∧ ¬ good j.val := by
  classical
  by_cases n0 : ¬ good 0
  · exact ⟨0,(fun k fit => by change k < 0 at fit; omega),n0⟩
  have g0 := Classical.not_not.mp n0
  by_cases n1 : ¬ good 1
  · refine ⟨1,?_,n1⟩
    intro k fit
    have zero : k = 0 := by change k < 1 at fit; omega
    exact zero.symm ▸ g0
  have g1 := Classical.not_not.mp n1
  by_cases n2 : ¬ good 2
  · refine ⟨2,?_,n2⟩
    intro k fit
    change k < 2 at fit
    have cases : k = 0 ∨ k = 1 := by omega
    rcases cases with rfl | rfl <;> assumption
  have g2 := Classical.not_not.mp n2
  refine ⟨3,?_,?_⟩
  · intro k fit
    change k < 3 at fit
    have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> assumption
  · intro g3
    apply missing
    intro k fit
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> assumption

inductive FrontCandidate (p : Placement) (s : Machine) (base input output : Address) : Machine → Prop where
  | count : FrontCandidate p s base input output (ingressState p s base input output)
  | prefixRejected (i : Fin 4) : FrontCandidate p s base input output (checkedPrefix p s base input output (i.val+1))
  | body : FrontCandidate p s base input output (checkedBody p s base input output)
  | scan : FrontCandidate p s base input output (linear (checkedBody p s base input output) .x6 0 (base+114#64))

inductive FrontTraceCase (p : Placement) (s : Machine) (base input output : Address) : List PublicAccess → Prop where
  | count (short : (countWord p s input).toNat < 4) :
      FrontTraceCase p s base input output (ingressTrace base input)
  | prefixRejected (i : Fin 4) (enough : 4 ≤ (countWord p s input).toNat)
      (earlier : ∀ j < i.val, octet p (prefixStart p s base input output) (inputAddress p s base input output) j =
        expectedPrefix j)
      (wrong : octet p (prefixStart p s base input output) (inputAddress p s base input output) i.val ≠ expectedPrefix i.val) :
      FrontTraceCase p s base input output
        (ingressTrace base input ++ descriptorTrace base input ++ checkedPrefixTrace base (inputAddress p s base input output) (i.val+1))
  | body (enough : 4 ≤ (countWord p s input).toNat) (good : prefixValid p s base input output)
      (shape : ((countWord p s input).toNat - 4) % 4 = 1) :
      FrontTraceCase p s base input output
        (ingressTrace base input ++ descriptorTrace base input ++
          checkedPrefixTrace base (inputAddress p s base input output) 4 ++ bodyCheckTrace base)
  | scan (valid : inputValid p s base input output) :
      FrontTraceCase p s base input output
        (ingressTrace base input ++ descriptorTrace base input ++
          checkedPrefixTrace base (inputAddress p s base input output) 4 ++ bodyCheckTrace base ++ [pcEvent base 112])

theorem input_front {p : Placement} {s : Machine} {base input output : Address}
    (h : FrontGrant p s base input output) :
    ∃ steps ≤ 26, ∃ final, RunsFor base steps s final ∧ final.mem = s.mem ∧
      GPR.x10.get final = some 5 ∧ FrontCandidate p s base input output final ∧
      (if inputValid p s base input output then
        final = linear (checkedBody p s base input output) .x6 0 (base+114#64)
      else final.regs.get? .PC = some (base+326#64)) ∧
      ∃ events, ObservedSteps base s events final ∧ FrontTraceCase p s base input output events := by
  classical
  let count := countWord p s input
  have first := enter h.ingress
  have ingress := enter_observed h.ingress
  have m0 := ingress_mem p s base input output
  have st0 := ingress_status p s base input output
  by_cases insufficient : ¬ 4 ≤ count.toNat
  · have bad : ¬ inputValid p s base input output := fun valid => insufficient valid.1
    have pc := ingress_pc p s base input output
    have tooShort : count.toNat < 4 := by omega
    rw [if_pos tooShort] at pc
    exact ⟨6,by decide,_,first,m0,st0,.count,by rw [if_neg bad]; exact pc,
      _,ingress,.count tooShort⟩
  have enough : 4 ≤ count.toNat := Classical.not_not.mp insufficient
  have second := enter_prefix (h.descriptor enough)
  have descriptor := ingress.append (enter_prefix_observed (h.descriptor enough))
  have inspected := first.trans second
  let stage := prefixStart p s base input output
  let text := inputAddress p s base input output
  have offset := offset_frame (ingressState p s base input output) base input
    (textOffset p (ingressState p s base input output) input)
  have m1 : stage.mem = s.mem := offset.1.trans m0
  have st1 : GPR.x10.get stage = some 5 := offset.2.trans st0
  by_cases wrongPrefix : ¬ prefixValid p s base input output
  · have bad : ¬ inputValid p s base input output := fun valid => wrongPrefix valid.2.1
    obtain ⟨ij,earlier,wrong⟩ := first_invalid_prefix
      (fun j => octet p stage text j = expectedPrefix j) wrongPrefix
    obtain ⟨run,pc⟩ := prefix_reject (h.octetGrants enough) ij earlier wrong
    have memory := (checked_memory p stage base text (ij.val+1)).trans m1
    have status := (prefix_keeps_status p stage base text (ij.val+1)).trans st1
    exact ⟨8 + (3 * ij.val+3),by have := ij.isLt; omega,_,inspected.trans run,memory,status,
      .prefixRejected ij,by rw [if_neg bad]; exact pc,
      _,descriptor.append (observed_prefix_reject (h.octetGrants enough) ij earlier),.prefixRejected ij enough earlier wrong⟩
  have goodPrefix : prefixValid p s base input output := Classical.not_not.mp wrongPrefix
  have checked := prefix_check (h.octetGrants enough) 4 (by decide) goodPrefix
  have prepared := (inspected.trans checked).trans (check_body (h.body enough goodPrefix))
  have observations := (descriptor.append (observed_prefix_check (h.octetGrants enough) 4 (by decide) goodPrefix)).append
    (check_body_observed (h.body enough goodPrefix))
  have frame := body_frame (checkedPrefix p s base input output 4) base text count
  have memory : (checkedBody p s base input output).mem = s.mem :=
    frame.1.trans ((checked_memory p stage base text 4).trans m1)
  have status : GPR.x10.get (checkedBody p s base input output) = some 5 :=
    frame.2.trans ((prefix_keeps_status p stage base text 4).trans st1)
  have pc := body_check_pc (checkedPrefix p s base input output 4) base text count enough
  by_cases shape : (count.toNat-4) % 4 = 1
  · have bad : ¬ inputValid p s base input output := fun valid => valid.2.2 shape
    rw [if_pos shape] at pc
    exact ⟨25,by decide,_,prepared,memory,status,.body,by rw [if_neg bad]; exact pc,
      _,observations,.body enough goodPrefix shape⟩
  · have valid : inputValid p s base input output := ⟨enough,goodPrefix,shape⟩
    rw [if_neg shape] at pc
    have cursor : Cursor p base 39 (checkedBody p s base input output) := ⟨h.startScan valid,pc⟩
    have last := start_validation cursor
    refine ⟨26,by decide,_,.snoc prepared last,(linear_memory _ _ _ _).trans memory,?_,.scan,
      by rw [if_pos valid],_,observations.append (start_validation_observed cursor),.scan valid⟩
    exact (linear_get_other _ _ _ _ _ (by decide)).trans status

end Discv5.ENRTextDecode.RISCV64
