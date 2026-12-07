import Proofs.Discv5ENRTextDecodeRISCV64Control
import Proofs.Discv5ENRTextDecodeRISCV64Arithmetic

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView)

private theorem offset_add (base : Address) (i j : Nat) :
    base + BitVec.ofNat 64 i + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (i+j) := by
  rw [BitVec.add_assoc,BitVec.ofNat_add]

def expectedPrefix (n : Nat) : BitVec 8 := ([101,110,114,58] : List (BitVec 8))[n]!
def octet (p : Placement) (s : Machine) (text : Address) (i : Nat) : BitVec 8 :=
  (codeView p s).byteAt (text + BitVec.ofNat 64 i)

def prefixPC (base : Address) (i : Nat) := base + BitVec.ofNat 64 (50 + 12 * i)
def afterPrefixLoad (s : Machine) (base : Address) (i : Nat) (byte : BitVec 8) :=
  linear s .x6 (byte.zeroExtend 64) (prefixPC base i + 4#64)
def afterPrefixConstant (s : Machine) (base : Address) (i : Nat) (byte : BitVec 8) :=
  linear (afterPrefixLoad s base i byte) .x17 ((expectedPrefix i).zeroExtend 64) (prefixPC base i + 8#64)
def afterPrefixBranch (s : Machine) (base : Address) (i : Nat) (byte : BitVec 8) :=
  let staged := put (afterPrefixConstant s base i byte) .nextPC (prefixPC base (i + 1))
  if byte = expectedPrefix i then put staged .PC (prefixPC base (i + 1))
  else put (put staged .nextPC (base + 326#64)) .PC (base + 326#64)

private def loadSite (i : Fin 4) : Fin 144 := ⟨22 + 3 * i.val,by omega⟩
private def constantSite (i : Fin 4) : Fin 144 := ⟨23 + 3 * i.val,by omega⟩
private def branchSite (i : Fin 4) : Fin 144 := ⟨24 + 3 * i.val,by omega⟩
private def rejectDisp (i : Fin 4) : BitVec 13 := BitVec.ofNat 13 (268 - 12 * i.val)

private theorem prefix_geometry (i : Fin 4) :
    let n := i.val
    (siteAt (loadSite i)).offset = 50 + 12 * n ∧
    (siteAt (constantSite i)).offset = 54 + 12 * n ∧
    (siteAt (branchSite i)).offset = 58 + 12 * n ∧
    (siteAt (loadSite i)).encoding.width = 4 ∧ (siteAt (constantSite i)).encoding.width = 4 ∧
    (siteAt (branchSite i)).encoding.width = 4 ∧
    (siteAt (loadSite i)).scalar = .LOAD (BitVec.ofNat 12 n,GPR.x9.index,GPR.x6.index,true,1) ∧
    (siteAt (constantSite i)).scalar = .ITYPE ((expectedPrefix n).zeroExtend 12,GPR.x0.index,GPR.x17.index,.ADDI) ∧
    (siteAt (branchSite i)).scalar = .BTYPE (rejectDisp i,GPR.x17.index,GPR.x6.index,.BNE) ∧
    (BitVec.ofNat 12 n).signExtend 64 = BitVec.ofNat 64 n ∧
    ((expectedPrefix n).zeroExtend 12).signExtend 64 = (expectedPrefix n).zeroExtend 64 ∧
    (BitVec.ofNat 64 (58 + 12 * n) + (rejectDisp i).signExtend 64 = 326#64) := by
  obtain ⟨n,hn⟩ := i
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

structure PrefixGrant (p : Placement) (s : Machine) (base text : Address) (i : Fin 4) : Prop where
  executeStart : ExecutionBoundary p s base
  pc : s.regs.get? .PC = some (prefixPC base i.val)
  textReg : GPR.x9.get s = some text
  grant : ReadBoundary p (put s .nextPC (prefixPC base i.val + 4#64))
    (text + BitVec.ofNat 64 i.val) 1
  executeConstant : ExecutionBoundary p (afterPrefixLoad s base i.val (octet p s text i.val)) base
  executeBranch : ExecutionBoundary p (afterPrefixConstant s base i.val (octet p s text i.val)) base
  compressed : let staged := put (afterPrefixConstant s base i.val (octet p s text i.val)) .nextPC (prefixPC base (i.val + 1))
    (currentlyEnabled .Ext_Zca).run staged = .ok true staged

private theorem target_even {b : Address} (aligned : b.toNat % 4 = 0) :
    Sail.BitVec.access (b + 326#64) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  change (b.toNat + 326) % 2 = 0
  omega

private theorem widened_byte (a b : BitVec 8) : a.zeroExtend 64 = b.zeroExtend 64 ↔ a = b := by
  constructor
  · intro h
    have get := congrArg (BitVec.setWidth 8) h
    simpa [BitVec.zeroExtend] using get
  · intro h
    rw [h]

def prefixOctetTrace (base text : Address) (i : Nat) : List PublicAccess :=
  [dataReadEvent base (50 + 12 * i) (text + BitVec.ofNat 64 i) 1,
    pcEvent base (54 + 12 * i),pcEvent base (58 + 12 * i)]

set_option maxHeartbeats 2500000 in
theorem prefix_octet_observed {p : Placement} {s : Machine} {base text : Address} (i : Fin 4)
    (entry : PrefixGrant p s base text i) :
    ObservedSteps base s (prefixOctetTrace base text i.val) (afterPrefixBranch s base i.val (octet p s text i.val)) := by
  obtain ⟨loadOff,constOff,branchOff,loadWidth,constWidth,branchWidth,loadOp,constOp,branchOp,
    signOff,signExpected,jumpOff⟩ := prefix_geometry i
  let byte := octet p s text i.val
  let a := afterPrefixLoad s base i.val byte
  let b := afterPrefixConstant s base i.val byte
  have loadPC : sitePC base (loadSite i) = prefixPC base i.val := by unfold sitePC prefixPC; rw [loadOff]
  have loadNext : sitePC base (loadSite i) + BitVec.ofNat 64 (siteAt (loadSite i)).encoding.width =
      prefixPC base i.val + 4#64 := by rw [loadPC,loadWidth]
  have constantPC : sitePC base (constantSite i) = prefixPC base i.val + 4#64 := by
    unfold sitePC prefixPC
    rw [constOff,offset_add]
    congr 2 <;> omega
  have constantNext : sitePC base (constantSite i) + BitVec.ofNat 64 (siteAt (constantSite i)).encoding.width =
      prefixPC base i.val + 8#64 := by
    rw [constantPC,constWidth]
    change prefixPC base i.val + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have branchPC : sitePC base (branchSite i) = prefixPC base i.val + 8#64 := by
    unfold sitePC prefixPC
    rw [branchOff,offset_add]
    congr 2 <;> omega
  have branchNext : sitePC base (branchSite i) + BitVec.ofNat 64 (siteAt (branchSite i)).encoding.width =
      prefixPC base (i.val + 1) := by
    unfold sitePC prefixPC
    rw [branchOff,branchWidth,BitVec.add_assoc,← BitVec.ofNat_add]
    congr 2 <;> omega
  have target : sitePC base (branchSite i) + (rejectDisp i).signExtend 64 = base + 326#64 := by
    unfold sitePC
    rw [branchOff,BitVec.add_assoc,jumpOff]
  have stageLoad := entry.grant
  let stage := put s .nextPC (prefixPC base i.val + 4#64)
  have readReg : GPR.x9.get stage = some text := by unfold stage; rw [GPR.get_next]; exact entry.textReg
  have valueLoad := loadByte_from_grant stageLoad .x9 (BitVec.ofNat 64 i.val) readReg rfl
  have read : let pre := put s .nextPC (sitePC base (loadSite i) + BitVec.ofNat 64 (siteAt (loadSite i)).encoding.width)
      (vmem_read GPR.x9.index ((BitVec.ofNat 12 i.val).signExtend 64) 1 (.Load .Data) false false false).run pre =
        .ok (.Ok byte) pre := by
    rw [loadNext,signOff]
    exact valueLoad
  have cLoad : Cursor p base (loadSite i) s := ⟨entry.executeStart,loadPC.symm ▸ entry.pc⟩
  have r1 := byte_load_at (loadSite i) .x9 .x6 (BitVec.ofNat 12 i.val) byte cLoad loadOp read
  dsimp only at r1
  rw [loadNext] at r1
  have cConstant : Cursor p base (constantSite i) a :=
    ⟨entry.executeConstant,constantPC.symm ▸ read_put _ _ _⟩
  have r2 := addi_at (constantSite i) .x0 .x17 ((expectedPrefix i.val).zeroExtend 12) 0 cConstant constOp rfl
  dsimp only at r2
  have zeroAdd (x : Address) : (0 : Address)+x = x := BitVec.zero_add x
  rw [constantNext,zeroAdd,signExpected] at r2
  have cBranch : Cursor p base (branchSite i) b :=
    ⟨entry.executeBranch,branchPC.symm ▸ read_put _ _ _⟩
  have readByte : GPR.x6.get b = some (byte.zeroExtend 64) := by
    unfold b afterPrefixConstant
    rw [linear_get_other _ _ _ _ _ (by decide)]
    exact linear_get_same _ _ _ _ (by decide)
  have expected : GPR.x17.get b = some ((expectedPrefix i.val).zeroExtend 64) :=
    linear_get_same _ _ _ _ (by decide)
  have aligned : Sail.BitVec.access (sitePC base (branchSite i) + (rejectDisp i).signExtend 64) 0 = 0#1 := by
    rw [target]
    exact target_even entry.executeBranch.fetch.codeAligned
  have enabled : let pre := put b .nextPC (sitePC base (branchSite i) +
      BitVec.ofNat 64 (siteAt (branchSite i)).encoding.width)
      (currentlyEnabled .Ext_Zca).run pre = .ok true pre := by
    rw [branchNext]
    exact entry.compressed
  have r3 := branch_at (branchSite i) .different .x6 .x17 (rejectDisp i)
    (byte.zeroExtend 64) ((expectedPrefix i.val).zeroExtend 64) cBranch branchOp readByte expected aligned enabled
  dsimp only at r3
  rw [branchNext,target] at r3
  have comparison : (retireWithin base).run b = .ok true (afterPrefixBranch s base i.val byte) := by
    unfold afterPrefixBranch
    by_cases same : byte = expectedPrefix i.val
    · have equal : (byte.zeroExtend 64 == (expectedPrefix i.val).zeroExtend 64) = true :=
        beq_iff_eq.mpr ((widened_byte _ _).2 same)
      rw [if_pos same]
      simpa only [Guard.test,bne,equal,Bool.not_true,Bool.false_eq_true,if_false] using r3
    · have unequal : (byte.zeroExtend 64 == (expectedPrefix i.val).zeroExtend 64) = false :=
        Bool.eq_false_iff.mpr (fun h => same ((widened_byte _ _).1 (beq_iff_eq.mp h)))
      rw [if_neg same]
      simpa only [Guard.test,bne,unequal,Bool.not_false,if_true] using r3
  have loaded := one_observed (loadSite i) cLoad.ordinary cLoad.pc r1
  have event := scalar_read_event (s:=s) (base:=base) (i:=loadSite i) (src:=.x9) loadOp entry.textReg
  rw [loadOff,signOff] at event
  rw [event] at loaded
  have r2Step : (retireWithin base).run a = .ok true b := r2
  have constant := one_plain (constantSite i) cConstant.ordinary cConstant.pc r2Step
    (by rw [constOp]; rfl)
  have branch := one_plain (branchSite i) cBranch.ordinary cBranch.pc comparison
    (by rw [branchOp]; rfl)
  rw [constOff] at constant
  rw [branchOff] at branch
  exact loaded.append (constant.append branch)

theorem prefix_octet {p : Placement} {s : Machine} {base text : Address} (i : Fin 4)
    (entry : PrefixGrant p s base text i) :
    RunsFor base 3 s (afterPrefixBranch s base i.val (octet p s text i.val)) :=
  (prefix_octet_observed i entry).monitored

end Discv5.ENRTextDecode.RISCV64
