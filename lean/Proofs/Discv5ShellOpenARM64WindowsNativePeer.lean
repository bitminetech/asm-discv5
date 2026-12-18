import Proofs.Discv5ShellOpenARM64WindowsChildPeer
import Proofs.Discv5ShellReceiveARM64WindowsEndpointPeer
import Proofs.Discv5ShellReceiveARM64LinuxTrapPeer

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellReceive.ARM64.Linux (Apart patch patch_readable patch_allPerm patch_read8 patch_read32)

def Peer (owner : State) (addr : Address) : Prop :=
  (∀ r ∈ executableRegions owner ++ readableRegions owner ++ writableRegions owner, ¬ r.Contains addr) ∧
  ∀ i < 4, continuation owner + BitVec.ofNat 64 i ≠ addr

theorem InLoan.apart {regions : List Region} {peer addr size}
    (loan : InLoan regions addr size) (away : ∀ r ∈ regions, ¬ r.Contains peer) : Apart peer addr size := by
  intro i hi same
  obtain ⟨r, member, contained⟩ := loan i hi
  exact away r member (same ▸ contained)

theorem Peer.read {s t a p n} (away : Peer s a) (loan : ReadLoan s t p n) : Apart a p n :=
  loan.1.apart (fun r member => away.1 r (by simp [member]))

theorem Peer.write {s t a p n} (away : Peer s a) (loan : WriteLoan s t p n) : Apart a p n :=
  loan.1.apart (fun r member => away.1 r (by simp [member]))

theorem read_loan_patch {s t a p n} (away : Peer s a) (loan : ReadLoan s t p n) (byte : BitVec 8) :
    ReadLoan (patch s a byte) (patch t a byte) p n :=
  ⟨loan.1, (patch_readable _ _ _ _ _ (away.read loan)).trans loan.2⟩

theorem write_loan_patch {s t p n} (loan : WriteLoan s t p n) (a : Address) (byte : BitVec 8) :
    WriteLoan (patch s a byte) (patch t a byte) p n :=
  ⟨loan.1, (patch_allPerm _ _ _ _ _ _).trans loan.2⟩

theorem nativeLoan_patch {s t a op} (away : Peer s a) (loan : NativeLoan s t op) (byte : BitVec 8) :
    NativeLoan (patch s a byte) (patch t a byte) op := by
  cases op with
  | socket | close | lastError | cleanup => trivial
  | startup => exact write_loan_patch loan a byte
  | ioctl => exact ⟨read_loan_patch away loan.1 byte, write_loan_patch loan.2 a byte⟩
  | setOption | bind => exact read_loan_patch away loan byte
  | name => exact ⟨write_loan_patch loan.1 a byte, read_loan_patch away loan.2.1 byte,
      write_loan_patch loan.2.2 a byte⟩

theorem arguments_patch {s t a op} (away : Peer s a) (loan : NativeLoan s t op) (byte : BitVec 8) :
    arguments (patch t a byte) op = arguments t op := by
  cases op with
  | socket | close | startup | lastError | cleanup => rfl
  | ioctl => exact congrArg (Call.ioctl _ _ _) (patch_read32 _ _ _ _ (away.read loan.1))
  | setOption => exact congrArg (Call.setOption _ _ _ _ _) (patch_read32 _ _ _ _ (away.read loan))
  | name => exact congrArg (Call.name _ _ _) (patch_read32 _ _ _ _ (away.read loan.2.1))
  | bind =>
    apply congrArg (Call.bind _ _ _)
    apply List.map_congr_left
    intro j hj
    exact congrArg UInt8.ofBitVec (patch_read8 _ _ _ _ (away.read loan j (List.mem_range.mp hj)))

private theorem apply_patch (m : Memory) (a : Address) (byte : BitVec 8) (xs : List (Address × UInt8))
    (away : ∀ p ∈ xs, p.1 ≠ a) :
    xs.foldl (fun mem pair => mem.write8 pair.1 pair.2.toBitVec) (m.write8 a byte) =
      (xs.foldl (fun mem pair => mem.write8 pair.1 pair.2.toBitVec) m).write8 a byte := by
  induction xs generalizing m with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldl_cons]
    rw [Discv5.StoreBE.ARM64.write8_commute _ _ _ _ _ (Ne.symm (away p List.mem_cons_self))]
    exact ih _ (fun item member => away item (List.mem_cons_of_mem _ member))

theorem resume_patch {s t a op} (away : Peer s a) (loan : NativeLoan s t op) (byte : BitVec 8)
    (c : Environment) (old : Option UInt32) :
    resume c op old (patch t a byte) = patch (resume c op old t) a byte := by
  have outside : ∀ p ∈ writes c.toExchange (arguments t op), p.1 ≠ a := by
    cases op <;> simp only [arguments, writes, List.not_mem_nil, false_implies, implies_true]
    · intro p member
      obtain ⟨item, _, rfl⟩ := List.mem_map.mp member
      exact away.write loan item.1.val item.1.isLt
    · intro p member
      obtain ⟨item, _, rfl⟩ := List.mem_map.mp member
      exact away.write loan.2 item.1.val item.1.isLt
    · intro p member
      rcases List.mem_append.mp member with first | last
      · obtain ⟨item, _, rfl⟩ := List.mem_map.mp first
        exact away.write loan.1 item.1.val item.1.isLt
      · obtain ⟨item, _, rfl⟩ := List.mem_map.mp last
        exact away.write loan.2.2 item.1.val item.1.isLt
  have same : applyWrites (patch t a byte).mem (writes c.toExchange (arguments t op)) =
      (applyWrites t.mem (writes c.toExchange (arguments t op))).write8 a byte :=
    apply_patch t.mem a byte _ outside
  unfold resume
  rw [arguments_patch away loan byte, same]
  rfl

theorem api_patch {ep owner peer} (e : Entry ep owner) (away : Peer owner peer)
    (byte : BitVec 8) (op : Operation) : api (patch owner peer byte) op = api owner op := by
  have member : iatRegion owner op ∈ readableRegions owner :=
    List.mem_append_right _ (List.mem_map.mpr ⟨op, imported op, rfl⟩)
  apply Discv5.ShellReceive.ARM64.Linux.patch_read64
  intro i hi same
  apply away.1 (iatRegion owner op) (by simp [member])
  rw [← same]
  exact Discv5.Bucket.ARM64.offset_in (e.slots op).1 hi

end Discv5.ShellOpen.ARM64.Windows
