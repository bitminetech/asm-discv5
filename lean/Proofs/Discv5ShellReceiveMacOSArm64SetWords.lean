import Proofs.Discv5ShellReceiveMacOSArm64SelectUnavailable
import Proofs.Discv5ShellReceiveMacOSArm64SelectCopyout

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

def maskWord (fd : Nat) := 1#32 <<< (fd%32)
def setAddress (p : Address) (word : Nat) := p + BitVec.ofNat 64 (4*word)
def readSet (m : Memory) (p : Address) (word : Nat) := m.read32 (setAddress p word)
def putSet (m : Memory) (p : Address) (word : Nat) (v : BitVec 32) :=
  m.write32 (setAddress p word) v

theorem read_set_update (m : Memory) (p : Address) (i j : Nat) (v : BitVec 32)
    (hi : 4*i+4 ≤ 2^64) (hj : 4*j+4 ≤ 2^64) :
    readSet (putSet m p i v) p j = if j = i then v else readSet m p j := by
  by_cases eq : j = i
  · subst j; rw [if_pos rfl]; exact read_errno_write ..
  rw [if_neg eq]
  apply Discv5.ENREndpoint.ARM64.read32_same
  intro a ha
  apply word_outside
  intro b hb same
  unfold setAddress at same
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_right_inj,← BitVec.ofNat_add,← BitVec.ofNat_add] at same
  have index := congrArg BitVec.toNat same
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at index
  omega

theorem mask_bit (fd bit : Nat) :
    (maskWord fd).getLsbD bit = decide (bit = fd%32) := by
  simp only [maskWord,BitVec.getLsbD_shiftLeft]
  have inside : fd%32 < 32 := Nat.mod_lt _ (by decide)
  rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,BitVec.getLsbD_ofNat]
  have one (n : Nat) : (1 : Nat).testBit n = decide (n = 0) := by
    cases n <;> simp [Nat.testBit_succ]
  rw [one]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

def setBits (m : Memory) (p : Address) (x y : Nat) :=
  let first := putSet m p (x/32) (maskWord x)
  putSet first p (y/32) (readSet first p (y/32) ||| maskWord y)

def readBit (m : Memory) (p : Address) (fd : Nat) :=
  (readSet m p (fd/32)).getLsbD (fd%32)

theorem add_socket (m : Memory) (p : Address) (x fd : Nat)
    (fx : 4*(x/32)+4 ≤ 2^64) (f : 4*(fd/32)+4 ≤ 2^64)
    (clear : readSet m p (fd/32) = 0) :
    readBit (putSet m p (x/32) (maskWord x)) p fd = decide (fd = x) := by
  unfold readBit
  rw [read_set_update _ _ _ _ _ fx f,clear]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,← word_coordinates (a := fd) (b := x)]
  split <;> rename_i h <;> simp [mask_bit,h]

def SetImage (m : Memory) (p : Address) (x y : Nat) :=
  ∀ fd, fd/32 < selectWords x y → readBit m p fd = decide (fd = x ∨ fd = y)

theorem set_image (m : Memory) (p : Address) (x y : Nat) (fit : 4*selectWords x y ≤ 2^64)
    (clear : ∀ j < selectWords x y, readSet m p j = 0) : SetImage (setBits m p x y) p x y := by
  have high : x ≤ max x y := Nat.le_max_left ..
  have other : y ≤ max x y := Nat.le_max_right ..
  have fx : 4*(x/32)+4 ≤ 2^64 := by unfold selectWords at fit; omega
  have fy : 4*(y/32)+4 ≤ 2^64 := by unfold selectWords at fit; omega
  intro fd valid
  have f : 4*(fd/32)+4 ≤ 2^64 := by omega
  have socket := add_socket m p x fd fx f (clear _ valid)
  unfold readBit at socket
  unfold setBits readBit
  dsimp only
  rw [read_set_update _ _ _ _ _ fy f]
  by_cases same : fd/32 = y/32
  · rw [if_pos same,BitVec.getLsbD_or,mask_bit,← same,socket]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    omega
  · rw [if_neg same,socket]
    have neq : fd ≠ y := by omega
    simp [neq]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
