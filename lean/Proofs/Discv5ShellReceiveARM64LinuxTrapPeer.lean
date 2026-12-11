import Proofs.Discv5ShellReceiveARM64LinuxPeer

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def Peer (owner : State) (addr : Address) : Prop :=
  (∀ r ∈ executableRegions owner ++ readableRegions owner ++ writableRegions owner, ¬ r.Contains addr) ∧
  ∀ i < 4, continuation owner + BitVec.ofNat 64 i ≠ addr

def Apart (peer addr : Address) (size : Nat) : Prop :=
  ∀ i < size, addr + BitVec.ofNat 64 i ≠ peer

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

theorem apart_prefix {a p n} (apart : Apart a p n) {k} (fits : k ≤ n) :
    Apart a p k := fun j h => apart j (Nat.lt_of_lt_of_le h fits)

theorem apart_suffix {a p n} (apart : Apart a p n) {off k} (fits : off + k ≤ n) :
    Apart a (p + BitVec.ofNat 64 off) k := by
  intro j hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact apart (off+j) (by omega)

theorem patch_read16 (m : Memory) (a p : Address) (b : BitVec 8) (apart : Apart a p 2) :
    (m.write8 a b).read16 p = m.read16 p := by
  simp only [Memory.read16, BitVec.add_zero]
  have h0 := patch_read8 m a p b (by simpa only [BitVec.add_zero] using apart 0 (by decide))
  have h1 := patch_read8 m a (p + 1#64) b (apart 1 (by decide))
  rw [h0, h1]

theorem patch_read32 (m : Memory) (a p : Address) (b : BitVec 8) (apart : Apart a p 4) :
    (m.write8 a b).read32 p = m.read32 p := by
  simp only [Memory.read32]
  have h (i : Nat) (hi : i < 4) := patch_read8 m a (p + BitVec.ofNat 64 i) b (apart i hi)
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem patch_write16 (m : Memory) (a p : Address) (b : BitVec 8) (v : BitVec 16) (apart : Apart a p 2) :
    (m.write8 a b).write16 p v = (m.write16 p v).write8 a b := by
  have arrange (m : Memory) : m.write16 p v = m.writeBytes p [v.extractLsb' 0 8, v.extractLsb' 8 8] := by
    simp [Memory.write16, Memory.writeBytes, BitVec.add_zero]
  rw [arrange, arrange]
  exact Discv5.StoreBE.ARM64.writeBytes_commute_patch _ _ _ _ _
    (fun i hi => (apart i (by simpa using hi)).symm)

theorem patch_write32 (m : Memory) (a p : Address) (b : BitVec 8) (v : BitVec 32) (apart : Apart a p 4) :
    (m.write8 a b).write32 p v = (m.write32 p v).write8 a b := by
  rw [Discv5.ENREndpoint.ARM64.write32_bytes, Discv5.ENREndpoint.ARM64.write32_bytes]
  exact Discv5.StoreBE.ARM64.writeBytes_commute_patch _ _ _ _ _
    (fun i hi => (apart i (by simpa using hi)).symm)

theorem patch_partial {capacity : Nat} (m : Memory) (a p : Address) (b : BitVec 8)
    (writes : List (Fin capacity × UInt8)) (apart : Apart a p capacity) :
    writePartial (m.write8 a b) p writes = (writePartial m p writes).write8 a b := by
  unfold writePartial
  induction writes generalizing m with
  | nil => rfl
  | cons pair rest ih =>
    simp only [List.foldl_cons]
    rw [Discv5.StoreBE.ARM64.write8_commute _ _ _ _ _ (Ne.symm (apart pair.1.val pair.1.isLt))]
    exact ih _

private theorem patch_payload_bytes (m : Memory) (a p : Address) (b : BitVec 8)
    (bytes : List (UInt8 × Nat)) (apart : ∀ v ∈ bytes, p + BitVec.ofNat 64 v.2 ≠ a) :
    bytes.foldl (fun q (c,i) => q.write8 (p + BitVec.ofNat 64 i) c.toBitVec) (m.write8 a b) =
      (bytes.foldl (fun q (c,i) => q.write8 (p + BitVec.ofNat 64 i) c.toBitVec) m).write8 a b := by
  induction bytes generalizing m with
  | nil => rfl
  | cons pair rest ih =>
    simp only [List.foldl_cons]
    rw [Discv5.StoreBE.ARM64.write8_commute _ _ _ _ _ (Ne.symm (apart pair (by simp)))]
    exact ih _ (fun v h => apart v (by simp [h]))

theorem patch_poll_loan {s t a} (away : Peer s a) (loan : PollLoan s t) (byte : BitVec 8) :
    PollLoan (patch s a byte) (patch t a byte) :=
  ⟨read_loan_patch away loan.1 byte, write_loan_patch loan.2.1 a byte,
    fun yes => ⟨read_loan_patch away (loan.2.2 yes).1 byte, write_loan_patch (loan.2.2 yes).2 a byte⟩⟩

theorem patch_receive_loan {s t a} (away : Peer s a) (loan : ReceiveLoan s t) (byte : BitVec 8) :
    ReceiveLoan (patch s a byte) (patch t a byte) :=
  ⟨write_loan_patch loan.1 a byte, write_loan_patch loan.2.1 a byte,
    read_loan_patch away loan.2.2.1 byte, write_loan_patch loan.2.2.2.1 a byte, loan.2.2.2.2⟩

theorem poll_call_patch {s t a} (away : Peer s a) (loan : PollLoan s t) (byte : BitVec 8) :
    pollCall (patch t a byte) = pollCall t := by
  simp only [pollCall, patch_readReg64, show (patch t a byte).mem = t.mem.write8 a byte from rfl]
  have reads := away.read loan.1
  have events : Apart a (t.readReg64 .x0 + 4) 2 := apart_suffix reads (off := 4) (by decide)
  rw [patch_read32 _ _ _ _ (apart_prefix reads (by decide)), patch_read16 _ _ _ _ events]
  split
  · rfl
  · rename_i armed
    have timer := away.read (loan.2.2 armed).1
    have subsecond : Apart a (t.readReg64 .x2 + 8) 8 := apart_suffix timer (off := 8) (by decide)
    rw [patch_read64 _ _ _ _ (apart_prefix timer (by decide)), patch_read64 _ _ _ _ subsecond]

theorem receive_call_patch {s t a} (away : Peer s a) (loan : ReceiveLoan s t) (byte : BitVec 8) :
    receiveCall (patch t a byte) = receiveCall t := by
  simp only [receiveCall, patch_readReg64, show (patch t a byte).mem = t.mem.write8 a byte from rfl]
  rw [patch_read32 _ _ _ _ (away.read loan.2.2.1)]

theorem poll_memory_patch {s t a} (away : Peer s a) (loan : PollLoan s t) (byte : BitVec 8) (c : PollCompletion) :
    c.memory (patch t a byte) = (c.memory t).write8 a byte := by
  simp only [PollCompletion.memory, patch_readReg64, show (patch t a byte).mem = t.mem.write8 a byte from rfl]
  have records :
      c.revents.elim (t.mem.write8 a byte) (fun bits => (t.mem.write8 a byte).write16 (t.readReg64 .x0 + 6) bits) =
      (c.revents.elim t.mem (fun bits => t.mem.write16 (t.readReg64 .x0 + 6) bits)).write8 a byte := by
    cases c.revents with
    | none => rfl
    | some bits => exact patch_write16 _ _ _ _ _ (away.write loan.2.1)
  rw [records]
  split
  · rfl
  · rename_i armed
    cases c.residual with
    | none => rfl
    | some pair =>
      obtain ⟨secs,nanos⟩ := pair
      have timer := away.write (loan.2.2 armed).2
      simp only [Option.elim]
      have subsecond : Apart a (t.readReg64 .x2 + 8) 8 := apart_suffix timer (off := 8) (by decide)
      rw [patch_write64 _ _ _ _ _ (apart_prefix timer (by decide)), patch_write64 _ _ _ _ _ subsecond]

theorem receive_memory_patch {s t a} (away : Peer s a) (loan : ReceiveLoan s t)
    (byte : BitVec 8) (c : ReceiveCompletion) :
    c.memory (patch t a byte) = (c.memory t).write8 a byte := by
  simp only [ReceiveCompletion.memory, patch_readReg64, show (patch t a byte).mem = t.mem.write8 a byte from rfl]
  have payload :
      (match c.reply with
      | .transferred data => ((data.bytes.take packetCapacity).zipIdx).foldl
          (fun (m : Memory) (bi : UInt8 × Nat) => m.write8 (t.readReg64 .x1 + BitVec.ofNat 64 bi.2) bi.1.toBitVec) (t.mem.write8 a byte)
      | .oversized _ => t.mem.write8 a byte
      | .failed _ writes => writePartial (t.mem.write8 a byte) (t.readReg64 .x1) writes) =
      (match c.reply with
      | .transferred data => ((data.bytes.take packetCapacity).zipIdx).foldl
          (fun (m : Memory) (bi : UInt8 × Nat) => m.write8 (t.readReg64 .x1 + BitVec.ofNat 64 bi.2) bi.1.toBitVec) t.mem
      | .oversized _ => t.mem
      | .failed _ writes => writePartial t.mem (t.readReg64 .x1) writes).write8 a byte := by
    cases c.reply with
    | oversized => rfl
    | failed _ writes => exact patch_partial _ _ _ _ _ (away.write loan.1)
    | transferred data =>
      apply patch_payload_bytes
      rintro ⟨value, i⟩ member
      have found := List.mk_mem_zipIdx_iff_getElem?.mp member
      have fits := (List.getElem?_eq_some_iff.mp found).1
      exact away.write loan.1 i (Nat.lt_of_lt_of_le fits (List.length_take_le _ _))
  cases reply : c.reply
  all_goals rw [reply] at payload
  all_goals simp only at payload ⊢
  all_goals try rw [payload]
  all_goals rw [patch_partial _ _ _ _ _ (away.write loan.2.1)]
  all_goals cases c.senderLength
  all_goals first | rfl | exact patch_write32 _ _ _ _ _ (away.write loan.2.2.2.1)

end Discv5.ShellReceive.ARM64.Linux
