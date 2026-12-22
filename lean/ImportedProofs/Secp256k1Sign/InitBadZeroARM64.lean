import ImportedProofs.Secp256k1Sign.InitBadLaunchARM64

namespace Discv5.Init.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.ARM64 (Image imagesAt)
open RecordBuild.Change (window)

set_option maxRecDepth 56000
set_option maxHeartbeats 4200000

open Discv5.Zero.ARM64 (ImageLoaded Within)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_perm)

theorem stage_mem (s : State) : (invoke plan.link args .stage s).mem = s.mem := rfl

theorem stage_ptr (s : State) :
    Discv5.Zero.ARM64.destination (invoke plan.link args .stage s) = s.readReg64 .x0 := rfl

theorem stage_size (s : State) :
    Discv5.Zero.ARM64.size (invoke plan.link args .stage s) = (s.readReg64 .x1).toNat := rfl

def entered := invoke plan.link args .stage (startCPU cpu)

theorem entry_cells {q : Address} (h : Outside cpu q) :
    entered.mem.cells q = cpu.mem.cells q := by
  rw [entered,stage_mem,startCPU,(open_frame cpu saved).memory]
  exact writeWords_outside _ _ _ 12 _ h

theorem entry_perm (q : Address) : entered.mem.perm q = cpu.mem.perm q := by
  rw [entered,stage_mem,startCPU,(open_frame cpu saved).memory]
  exact writeWords_perm _ _ _ 12 _

theorem code_word (q : Address) (low : 1048576 ≤ q.toNat) (hi : q.toNat ≤ 2100000) :
    entered.mem.canExec q 4 = true ∧ entered.mem.read32 q = ram.read32 q := by
  have range (a : Address) (h : a.toNat < 4) : 1048576 ≤ (q + a).toNat := by
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  constructor
  · apply (allPerm_true_iff _ (·.x) _ _).mpr
    intro j hj
    rw [entry_perm,rx (range (BitVec.ofNat 64 j) (lt_of_le_of_lt (Nat.mod_le _ _) hj))]
    rfl
  · have octet (a : Address) (h : a.toNat < 4) :
        entered.mem.read8 (q+a) = ram.read8 (q+a) :=
      read8_of_cell _ (entry_cells (outside_save (by have := range a h; omega)))
    simp only [Memory.read32,octet 0#64 (by decide),octet 1#64 (by decide),
      octet 2#64 (by decide),octet 3#64 (by decide)]

theorem zero_loaded : ImageLoaded 2091200 entered.mem := by
  have words : ∀ j : Fin 10, let q := 2091200#64 + BitVec.ofNat 64 (4*j.val)
      q.toNat % 4 = 0 ∧ 1048576 ≤ q.toNat ∧ q.toNat ≤ 2100000 ∧
        ram.read32 q = Discv5.Zero.ARM64.words[j.val]! := by decide +kernel
  intro j
  obtain ⟨align,lo,hi,word⟩ := words j
  obtain ⟨exec,read⟩ := code_word _ lo hi
  exact ⟨align,exec,read.trans word⟩

theorem zero_ptr : Discv5.Zero.ARM64.destination entered = 917568 :=
  (stage_ptr _).trans launch.stage.dst

theorem zero_size : Discv5.Zero.ARM64.size entered = 2096 := by
  rw [entered,stage_size,launch.stage.len]
  rfl

theorem entry_back : Discv5.Zero.ARM64.continuation entered = 2097208 :=
  launch.stage.sitePC.link (l := plan.link)

theorem zero_loan : ZeroLoan plan .stage (startCPU cpu) := by
  constructor
  change Discv5.Zero.ARM64.InitAccess entered
  refine ⟨zero_loaded,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [zero_ptr,zero_size]
    apply (allPerm_true_iff _ (fun p => p.w && !p.x) _ _).mpr
    intro j hj
    rw [entry_perm]
    have lo : (917568#64 + BitVec.ofNat 64 j).toNat < 1048576 := by
      rw [location (by omega)]; omega
    have perm : cpu.mem.perm (917568 + BitVec.ofNat 64 j) = some (⟨true,true,false,false,true⟩ : Perm).rwx := by
      change some (if 1048576 ≤ (917568#64 + BitVec.ofNat 64 j).toNat then Perm.rx else
        ⟨true,true,false,false,true⟩).rwx = _
      rw [if_neg (Nat.not_le.mpr lo)]
    rw [perm]
    rfl
  · rw [zero_ptr,zero_size]
    rintro a ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
    have same := congrArg BitVec.toNat eq
    change (2091200#64 + BitVec.ofNat 64 i).toNat = (917568#64 + BitVec.ofNat 64 j).toNat at same
    rw [location (by omega),location (by omega)] at same
    omega
  · change (2091200#64).toNat + 40 ≤ 2^64
    decide
  · rw [zero_ptr,zero_size]
    change (917568#64).toNat + 2096 ≤ 2^64
    decide
  · rw [entry_back]
    rintro ⟨j,hj,eq⟩
    have same := congrArg BitVec.toNat eq
    change 2097208 = (2091200#64 + BitVec.ofNat 64 j).toNat at same
    rw [location (by omega)] at same
    omega
  · rw [entry_back]; decide
  · rw [entry_back]
    exact (code_word _ (by decide) (by decide)).1

end Discv5.Init.ARM64.Example
