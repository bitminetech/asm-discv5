import ImportedProofs.Secp256k1Sign.InitBadReadyX86_64
import ImportedProofs.Secp256k1Sign.InitBadZeroX86_64

namespace Discv5.Init.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.X86_64 (Image family)
open Crypto.Keccak256 (byteLength)
open RecordBuild.Change (window)

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

def quiet (s : Crypto.Baseline.BorrowScope) : Crypto.X86_64.Environment s where
  memory _ c := c.mem
  event _ _ := ⟨fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩
  keeps _ _ _ _ := rfl
  permitted _ _ := ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩

theorem held {b n : Nat} (fit : b+n ≤ 4194304)
    (away : b+n ≤ 916232 ∨ 917633 ≤ b) (i : Nat) (hi : i < n) :
    let q := BitVec.ofNat 64 b + BitVec.ofNat 64 i
    keyScope.protected q ∧ ¬keyAuth.writable q := by
  dsimp only
  refine ⟨protected_byte ?_,?_⟩
  · rw [location (by omega)]
    omega
  · change ¬writable _
    unfold writable
    rw [location (by omega)]
    omega

def loan {u : Cpu} (m : Mounted (invoke plan.link args .publicKey (atKey u))) :
    KeyAccess plan.link args (atKey u) where
  scope := keyScope
  authority := keyAuth
  ready := m.ready
  env := quiet _
  tick := 0
  config := plan.config
  kept := by
    intro i hi low
    change keyScope.protected (917568#64 + BitVec.ofNat 64 i) ∧
      ¬writable (917568#64 + BitVec.ofNat 64 i)
    refine ⟨protected_byte ?_,?_⟩
    · rw [location (by omega)]
      omega
    · unfold writable
      rw [location (by omega)]
      omega

theorem fence {u : Cpu} (m : Mounted (invoke plan.link args .publicKey (atKey u))) :
    KeyFence (p := plan) (loan m) := by
  constructor
  · exact held (b := 131072) (n := 152) (by decide) (by decide)
  · exact held (b := 393216) (n := 245392) (by decide) (by decide)
  · exact held (b := 919672) (n := 56) (by decide) (by decide)
  · exact held (b := 2097152) (n := 371) (by decide) (by decide)

theorem start_access : StartAccess plan cpu := by
  refine ⟨zero_loan,?_⟩
  intro u tr run
  have m := mounted (g := zero_loan) run
  exact ⟨loan m,fence m⟩

end Discv5.Init.X86_64.Example
