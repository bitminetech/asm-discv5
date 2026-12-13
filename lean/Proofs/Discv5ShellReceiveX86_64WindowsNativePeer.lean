import Proofs.Discv5ShellReceiveX86_64WindowsPeer
import Proofs.Discv5ShellReceiveX86_64LinuxPeer

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellNow.X86_64.Windows (Completion)
open Discv5.ShellSend.X86_64.Linux (patchMemory patch_outside patch_readN patch_writeN)
open Discv5.ShellReceive.X86_64.Linux (patch_write_byte)

private theorem patch_readSize (m : Mem) (a p : Val) (b : BitVec 8) (sz : Size)
    (outside : ∀ i < sz.bytes, a ≠ p + BitVec.ofNat 64 i) :
    (patchMemory m a b).readSize sz p = m.readSize sz p :=
  patch_readN m a p b sz.bytes outside

private theorem apart_slice {a p : Val} {m n k : Nat}
    (away : ∀ i < m, a ≠ p + BitVec.ofNat 64 i) (fit : k + n ≤ m) :
    ∀ i < n, a ≠ p + BitVec.ofNat 64 k + BitVec.ofNat 64 i := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact away _ (by omega)

theorem pollCall_peer {api owner address g s} (peer : Peer api owner address)
    (loan : pollLoan g owner s) (byte : BitVec 8) :
    pollCall (patch s address byte) = pollCall s := by
  have away := peer_read peer loan.2.1
  have handle := patch_readSize s.mem address s.regs.rcx byte .q
    (fun i fit => away i (by change i < 8 at fit; omega))
  have events := patch_readSize s.mem address (s.regs.rcx + 8) byte .w
    (apart_slice (k := 8) away (by decide))
  unfold pollCall
  change PollCall.mk _ _ _ ((patchMemory s.mem address byte).readSize .q s.regs.rcx)
    (((patchMemory s.mem address byte).readSize .w (s.regs.rcx+8)).truncate 16) = _
  rw [handle, events]
  rfl

theorem receiveCall_peer {api owner address g s} (peer : Peer api owner address)
    (loan : receiveLoan g owner s) (byte : BitVec 8) :
    receiveCall (patch s address byte) = receiveCall s := by
  have args := peer_read peer loan.2.1
  have sender := patch_readSize s.mem address (s.regs.rsp+40) byte .q
    (fun i fit => args i (by change i < 8 at fit; omega))
  have ptr := patch_readSize s.mem address (s.regs.rsp+48) byte .q (by
    have suffix := apart_slice (k := 8) args (show 8 + Size.q.bytes ≤ 16 by decide)
    simpa only [show s.regs.rsp+40+BitVec.ofNat 64 8 = s.regs.rsp+48 by bv_decide] using suffix)
  have count := patch_readSize s.mem address (receiveCall s).senderLength byte .d
    (peer_read peer loan.2.2.2.2.1)
  unfold receiveCall
  dsimp only [patch]
  rw [sender, ptr]
  exact congrArg (fun n : Val => ReceiveCall.mk s.regs.rcx s.regs.rdx (s.regs.r8.truncate 32)
    (s.regs.r9.truncate 32) (s.mem.readSize .q (s.regs.rsp+40))
    (s.mem.readSize .q (s.regs.rsp+48)) (n.truncate 32)) count

private theorem writeBytes_peer (m : Mem) (address p : Val) (byte : BitVec 8)
    (writes : List (Nat × UInt8))
    (apart : ∀ x ∈ writes, address ≠ p + BitVec.ofNat 64 x.1) :
    writeBytes (patchMemory m address byte) p writes =
      patchMemory (writeBytes m p writes) address byte := by
  induction writes generalizing m with
  | nil => rfl
  | cons x more ih =>
      obtain ⟨i, value⟩ := x
      unfold writeBytes
      simp only [List.foldl_cons]
      rw [patch_write_byte _ _ _ _ _ (apart (i, value) (by simp))]
      exact ih _ (fun y member => apart y (List.mem_cons_of_mem _ member))

theorem writeHome_peer {m : Mem} {address rsp : Val} {byte : BitVec 8} (c : Completion)
    (away : ∀ i < 32, address ≠ rsp + 8 + BitVec.ofNat 64 i) :
    c.writeHome rsp (patchMemory m address byte) =
      patchMemory (c.writeHome rsp m) address byte := by
  unfold Completion.writeHome
  induction c.homeWrites generalizing m with
  | nil => rfl
  | cons x more ih =>
      obtain ⟨i, value⟩ := x
      simp only [List.foldl_cons]
      rw [patch_write_byte _ _ _ _ _ (away _ i.isLt)]
      exact ih

theorem nativeReturn_peer {api owner address g s} (peer : Peer api owner address)
    (loan : homeLoan g owner s) (c : Completion) (status : BitVec 32) (m : Mem) (byte : BitVec 8) :
    nativeReturn c status (patchMemory m address byte) (patch s address byte) =
      patch (nativeReturn c status m s) address byte := by
  have home := writeHome_peer (m := m) (byte := byte) c (peer_write peer loan.2)
  have ret := patch_readSize s.mem address s.regs.rsp byte .q (peer_read peer loan.1)
  simp only [nativeReturn, patch, Completion.finish, home, ret]

theorem pollMemory_peer {api owner address g s} (peer : Peer api owner address)
    (loan : pollLoan g owner s) (c : PollCompletion) (byte : BitVec 8) :
    pollMemory c (patch s address byte) = patchMemory (pollMemory c s) address byte := by
  have args := pollCall_peer peer loan byte
  unfold pollMemory
  rw [args]
  cases c.revents with
  | none => rfl
  | some v =>
    exact patch_writeN _ _ _ _ _ 2 (peer_write peer loan.2.2)

theorem receiveMemory_peer {api owner address g s socket} (peer : Peer api owner address)
    (loan : receiveLoan g owner s) (c : ReceiveCompletion socket) (byte : BitVec 8) :
    receiveMemory c (patch s address byte) = patchMemory (receiveMemory c s) address byte := by
  have args := receiveCall_peer peer loan byte
  have data := writeBytes_peer s.mem address (receiveCall s).payload byte c.payloadPatches
    (fun pair member => peer_write peer loan.2.2.1 _ (c.payload_offsets pair member))
  have sender := writeBytes_peer (writeBytes s.mem (receiveCall s).payload c.payloadPatches)
    address (receiveCall s).sender byte
    (c.senderPatches.map fun (i,b) => (i.val, b)) (by
      intro pair member
      rcases List.mem_map.mp member with ⟨⟨offset, value⟩, _, rfl⟩
      exact peer_write peer loan.2.2.2.1 _ offset.isLt)
  unfold receiveMemory
  rw [args]
  change c.senderLength.elim (writeBytes (writeBytes (patchMemory s.mem address byte) _ _) _ _)
    (fun len => (writeBytes (writeBytes (patchMemory s.mem address byte) _ _) _ _).writeSize .d _ _) = _
  rw [data, sender]
  cases c.senderLength with
  | none => rfl
  | some v => exact patch_writeN _ _ _ _ _ 4 (peer_write peer loan.2.2.2.2.2)

theorem senderFields_peer (s : Cpu) (address : Val) (byte : BitVec 8)
    (away : ∀ i < 24, address ≠ s.regs.rdi + BitVec.ofNat 64 i) :
    Discv5.ShellEndpoint.X86_64.fields .windows (patch s address byte) =
      Discv5.ShellEndpoint.X86_64.fields .windows s := by
  have readAt (sz : Size) (offset : Nat) (fit : offset + sz.bytes ≤ 24) :=
    patch_readSize s.mem address (s.regs.rdi + BitVec.ofNat 64 offset) byte sz
      (apart_slice (k := offset) away fit)
  have f : (patchMemory s.mem address byte).readSize .w s.regs.rdi =
      s.mem.readSize .w s.regs.rdi := by simpa using readAt .w 0 (by decide)
  have p2 := patch_outside s.mem address (s.regs.rdi + 2#64) byte (away 2 (by decide)).symm
  have p3 := patch_outside s.mem address (s.regs.rdi + 3#64) byte (away 3 (by decide)).symm
  have a4 := readAt .d 4 (by decide)
  have a8 := readAt .q 8 (by decide)
  have a16 := readAt .q 16 (by decide)
  simp [Discv5.ShellEndpoint.X86_64.fields, Discv5.ShellEndpoint.X86_64.familyTag,
    Discv5.ShellEndpoint.X86_64.family, Discv5.ShellEndpoint.X86_64.input, patch,
    f, p2, p3, a4, a8, a16]

theorem receiveSender_peer {api owner address g s socket} (peer : Peer api owner address)
    (loan : receiveLoan g owner s) (c : ReceiveCompletion socket) (byte : BitVec 8)
    (valid : receiveSenderValid s c) : receiveSenderValid (patch s address byte) c := by
  unfold receiveSenderValid at *
  cases reply : c.reply with
  | failed | oversized => trivial
  | transferred dg =>
      simp only [reply] at valid ⊢
      rw [receiveMemory_peer peer loan c byte, receiveCall_peer peer loan byte]
      let written : Cpu := { s with
        mem := receiveMemory c s
        regs := {s.regs with rdi := (receiveCall s).sender} }
      change Discv5.ShellEndpoint.reference
        (Discv5.ShellEndpoint.X86_64.fields .windows (patch written address byte)) = _
      rw [senderFields_peer written address byte
        (fun i fit => peer_write peer loan.2.2.2.1 i (by change i < 128; omega))]
      exact valid

end Discv5.ShellReceive.X86_64.Windows
