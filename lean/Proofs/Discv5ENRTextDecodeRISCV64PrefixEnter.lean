import Proofs.Discv5ENRTextDecodeRISCV64Prefix

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView)

def textOffset (p : Placement) (s : Machine) (descriptor : Address) : Address :=
  mappedBytes (codeView p s) (descriptor + 8#64) 8

def afterOffset (s : Machine) (base offset : Address) : Machine :=
  linear s .x9 offset (base + 48#64)

def afterTextAddress (s : Machine) (base descriptor offset : Address) : Machine :=
  linear (afterOffset s base offset) .x9 (offset + descriptor) (base + 50#64)

structure OffsetGrant (p : Placement) (s : Machine) (base descriptor : Address) : Prop where
  executeLoad : ExecutionBoundary p s base
  pc : s.regs.get? .PC = some (base + 44#64)
  pointer : GPR.x5.get s = some descriptor
  offset : ReadBoundary p (put s .nextPC (base + 48#64)) (descriptor + 8#64) 8
  aligned : (descriptor + 8#64).toNat % 8 = 0
  executeAdd : ExecutionBoundary p (afterOffset s base (textOffset p s descriptor)) base

def descriptorTrace (base descriptor : Address) : List PublicAccess :=
  [dataReadEvent base 44 (descriptor+8#64) 8,pcEvent base 48]

theorem enter_prefix_observed {p : Placement} {s : Machine} {base descriptor : Address}
    (entry : OffsetGrant p s base descriptor) :
    ObservedSteps base s (descriptorTrace base descriptor) (afterTextAddress s base descriptor (textOffset p s descriptor)) := by
  let stage := put s .nextPC (base + 48#64)
  let off := textOffset p s descriptor
  let a := afterOffset s base off
  have ptr : GPR.x5.get stage = some descriptor := by
    unfold stage
    rw [GPR.get_next]
    exact entry.pointer
  have read := loadWord_from_grant entry.offset .x5 8 ptr rfl entry.aligned
  have pc20 : sitePC base 20 + BitVec.ofNat 64 (siteAt 20).encoding.width = base + 48#64 := by
    change base + 44#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have exactRead : let pre := put s .nextPC (sitePC base 20 + BitVec.ofNat 64 (siteAt 20).encoding.width)
      (vmem_read GPR.x5.index ((8#12).signExtend 64) 8 (.Load .Data) false false false).run pre =
        .ok (.Ok off) pre := by
    rw [pc20]
    exact read
  have r1 := word_load_at 20 .x5 .x9 8 off ⟨entry.executeLoad,entry.pc⟩ rfl exactRead
  dsimp only at r1
  rw [pc20] at r1
  have c21 : Cursor p base 21 a := ⟨entry.executeAdd,read_put _ _ _⟩
  have offReg : GPR.x9.get a = some off := linear_get_same _ _ _ _ (by decide)
  have ptrReg : GPR.x5.get a = some descriptor :=
    (linear_get_other _ _ _ _ _ (by decide)).trans entry.pointer
  have r2 := binary_at 21 .add .x9 .x5 .x9 off descriptor c21 rfl offReg ptrReg
  have pc21 : sitePC base 21 + BitVec.ofNat 64 (siteAt 21).encoding.width = base + 50#64 := by
    change base + 48#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  dsimp only at r2
  rw [pc21] at r2
  have first := one_observed 20 entry.executeLoad entry.pc r1
  have access := scalar_read_event (s:=s) (base:=base) (i:=20) (src:=.x5) (dst:=GPR.x9.index)
    (imm:=8#12) (unsigned:=false) (width:=8) rfl entry.pointer
  rw [access] at first
  have second := one_plain 21 c21.ordinary c21.pc r2 rfl
  exact first.append second

theorem enter_prefix {p : Placement} {s : Machine} {base descriptor : Address}
    (entry : OffsetGrant p s base descriptor) :
    RunsFor base 2 s (afterTextAddress s base descriptor (textOffset p s descriptor)) :=
  (enter_prefix_observed entry).monitored

def prefixChecked (p : Placement) (s : Machine) (base text : Address) : Nat → Machine
  | 0 => s
  | n+1 =>
    let current := prefixChecked p s base text n
    afterPrefixBranch current base n (octet p s text n)

set_option maxHeartbeats 1000000 in
theorem checked_memory (p : Placement) (s : Machine) (base text : Address) (n : Nat) :
    (prefixChecked p s base text n).mem = s.mem := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixChecked]
    generalize prefixChecked p s base text n = current at ih ⊢
    generalize octet p s text n = byte
    have constant : (afterPrefixConstant current base n byte).mem = current.mem := by
      change (linear (afterPrefixLoad current base n byte) .x17 _ _).mem = _
      rw [linear_memory]
      change (linear current .x6 _ _).mem = _
      exact linear_memory _ _ _ _
    unfold afterPrefixBranch
    split <;> exact constant.trans ih

theorem checked_octet (p : Placement) (s : Machine) (base text : Address) (n i : Nat) :
    octet p (prefixChecked p s base text n) text i = octet p s text i := by
  unfold octet codeView Discv5.Copy.RISCV64.virtualMemory
  rw [checked_memory]

theorem checked_text (p : Placement) (s : Machine) (base text : Address) (n : Nat) :
    GPR.x9.get (prefixChecked p s base text n) = GPR.x9.get s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold prefixChecked afterPrefixBranch
    split <;>
      simp only [GPR.get_pc,GPR.get_next,afterPrefixConstant,afterPrefixLoad,
        linear_get_other _ _ _ _ _ (by decide : GPR.x9 ≠ .x17),
        linear_get_other _ _ _ _ _ (by decide : GPR.x9 ≠ .x6),ih]

theorem checked_pc (p : Placement) (s : Machine) (base text : Address) (n : Nat)
    (atPC : s.regs.get? .PC = some (prefixPC base 0))
    (valid : ∀ i < n, octet p s text i = expectedPrefix i) :
    (prefixChecked p s base text n).regs.get? .PC = some (prefixPC base n) := by
  cases n with
  | zero => exact atPC
  | succ n =>
    unfold prefixChecked afterPrefixBranch
    rw [if_pos (valid n (by omega))]
    exact read_put _ _ _

theorem prefix_check {p : Placement} {s : Machine} {base text : Address}
    (grants : ∀ i : Fin 4, (∀ j < i.val, octet p s text j = expectedPrefix j) →
      PrefixGrant p (prefixChecked p s base text i.val) base text i)
    (n : Nat) (fit : n ≤ 4) (valid : ∀ i < n, octet p s text i = expectedPrefix i) :
    RunsFor base (3 * n) s (prefixChecked p s base text n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have before : ∀ i < n, octet p s text i = expectedPrefix i := fun i hi => valid i (by omega)
    let j : Fin 4 := ⟨n,by omega⟩
    have round := prefix_octet j (grants j before)
    rw [checked_octet] at round
    have run := (ih (by omega) before).trans round
    simpa only [prefixChecked,Nat.mul_succ] using run

theorem prefix_reject {p : Placement} {s : Machine} {base text : Address}
    (grants : ∀ i : Fin 4, (∀ j < i.val, octet p s text j = expectedPrefix j) →
      PrefixGrant p (prefixChecked p s base text i.val) base text i)
    (i : Fin 4) (earlier : ∀ j < i.val, octet p s text j = expectedPrefix j)
    (invalid : octet p s text i.val ≠ expectedPrefix i.val) :
    RunsFor base (3 * i.val+3) s (prefixChecked p s base text (i.val+1)) ∧
      (prefixChecked p s base text (i.val+1)).regs.get? .PC = some (base+326#64) := by
  have previous := prefix_check grants i.val (by omega) earlier
  have round := prefix_octet i (grants i earlier)
  rw [checked_octet] at round
  refine ⟨previous.trans round,?_⟩
  unfold prefixChecked afterPrefixBranch
  rw [if_neg invalid]
  exact read_put _ _ _

def checkedPrefixTrace (base text : Address) (n : Nat) : List PublicAccess :=
  (List.range n).flatMap (prefixOctetTrace base text)

theorem observed_prefix_check {p : Placement} {s : Machine} {base text : Address}
    (grants : ∀ i : Fin 4, (∀ j < i.val, octet p s text j = expectedPrefix j) →
      PrefixGrant p (prefixChecked p s base text i.val) base text i)
    (n : Nat) (fit : n ≤ 4) (valid : ∀ i < n, octet p s text i = expectedPrefix i) :
    ObservedSteps base s (checkedPrefixTrace base text n) (prefixChecked p s base text n) := by
  induction n with
  | zero => exact .done s
  | succ n ih =>
    have before : ∀ i < n, octet p s text i = expectedPrefix i := fun i hi => valid i (by omega)
    let j : Fin 4 := ⟨n,by omega⟩
    have round := prefix_octet_observed j (grants j before)
    rw [checked_octet] at round
    have trace := (ih (by omega) before).append round
    simpa only [prefixChecked,checkedPrefixTrace,List.range_succ,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil] using trace

theorem observed_prefix_reject {p : Placement} {s : Machine} {base text : Address}
    (grants : ∀ i : Fin 4, (∀ j < i.val, octet p s text j = expectedPrefix j) →
      PrefixGrant p (prefixChecked p s base text i.val) base text i)
    (i : Fin 4) (earlier : ∀ j < i.val, octet p s text j = expectedPrefix j) :
    ObservedSteps base s (checkedPrefixTrace base text (i.val+1)) (prefixChecked p s base text (i.val+1)) := by
  have previous := observed_prefix_check grants i.val (by omega) earlier
  have round := prefix_octet_observed i (grants i earlier)
  rw [checked_octet] at round
  have trace := previous.append round
  simpa only [prefixChecked,checkedPrefixTrace,List.range_succ,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil] using trace

end Discv5.ENRTextDecode.RISCV64
