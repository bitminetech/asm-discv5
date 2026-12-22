import ImportedProofs.Secp256k1Sign.WhoEmptyLookupARM64

namespace Discv5.OnWhoareyou.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite writeWords_outside writeWords_perm)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)

set_option maxRecDepth 54000
set_option maxHeartbeats 5200000

open RequestFind.ARM64 (stack table slotData slotAddress readSlot request needle)
open Discv5.OnWhoareyou.Empty (input)

theorem below (q : Address) (h : q.toNat < 526336) :
    96 ≤ (q - 917504#64).toNat := by
  rw [BitVec.toNat_sub,show (917504#64).toNat = 917504 from rfl,Nat.mod_eq_of_lt (by omega)]
  omega

theorem data (q : Address) (h : q.toNat < 526336) :
    entered.mem.read8 q = (input .arm64).mem.read8 q := by
  rw [read q (below q h)]
  unfold contents
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rfl

theorem low (q : Address) (h : held (input .arm64) q ∨ (input .arm64).layout.actions.Contains q) :
    q.toNat < 526336 := by
  change ((65536 ≤ q.toNat ∧ q.toNat < 65536 + 245392) ∨
    (393216 ≤ q.toNat ∧ q.toNat < 393216 + 65536)) ∨
    (524288 ≤ q.toNat ∧ q.toNat < 524288 + 2048) at h
  omega

theorem search : SearchView (input .arm64) (slotData entered) (RequestFind.ARM64.request entered) := by
  have addr (j : Nat) :
      slotAddress (table entered) j = OnWhoareyou.request (input .arm64) j := by
    rw [← slot_offset,slotAddress,table_address]
    rfl
  have small (j k : Nat) (hj : j < 32) (hk : k < 152) :
      (OnWhoareyou.request (input .arm64) j + BitVec.ofNat 64 k).toNat < 526336 := by
    change (65536#64 + BitVec.ofNat 64 (233136 + 152*j) + BitVec.ofNat 64 k).toNat < 526336
    rw [← BitVec.ofNat_add,← BitVec.ofNat_add,BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  constructor
  · intro j hj
    rw [slotData,addr]
    exact data _ (small j 124 hj (by decide))
  · intro j hj k hk
    rw [slotData,addr]
    change entered.mem.read8 (_ + BitVec.ofNat 64 112 + BitVec.ofNat 64 k) = _
    apply data
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    change k < 12 at hk
    exact small j _ hj (by omega)
  · intro k hk
    rw [RequestFind.ARM64.request,needle,shape.2.2.2.2.1]
    change k < 12 at hk
    apply data
    change (393368#64 + BitVec.ofNat 64 k).toNat < 526336
    rw [index (b := 393368) (j := k) (by omega)]
    omega

theorem opening : Opening .linuxNode cpu (input .arm64) := by
  refine ⟨⟨save,rfl,entry,context_word,search⟩,(Empty.conditions _).space.valid,
    Empty.valid _,?_,?_⟩
  · intro q h
    have lt := low q h
    refine ⟨below _ lt,?_⟩
    change ¬(stack entered).Contains q
    rw [stack,shape.2.2.1]
    exact fun mem => (show 917408 ≤ q.toNat from mem.1).not_gt (by omega)
  · intro q h
    have lt := low q h
    change contents q = Empty.byte q
    unfold contents
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

end Discv5.OnWhoareyou.ARM64.Example
