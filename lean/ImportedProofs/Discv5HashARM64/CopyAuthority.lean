import ImportedProofs.Discv5HashARM64.Selection

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Completed wholeCall kept_status readBytes destination source size)

theorem after_copy_memory {base target : Address} {calls : CallWords} {s out : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (done : Completed (copyState s target) out events) :
    out.mem = (copyState s target).mem.writeBytes (stackPayloadAddress s)
      (readBytes (copyState s target).mem (s.readReg64 .x0) (count s)) := by
  let child := copyState s target
  have permit := copy_entry entry
  obtain ⟨expected, replay, returned, kept, memory, _⟩ := wholeCall permit.cursor rfl
  have completed : Completed child expected _ :=
    ⟨replay, returned, (kept_status kept).trans permit.cursor.live.running⟩
  obtain ⟨_, _, _, _, _, _, unique, _⟩ := _root_.ARM64.discv5_copy.equal.termination child permit
  have eq := (unique _ _ done).1.trans (unique _ _ completed).1.symm
  rw [eq]
  exact memory

private theorem writeBytes_canRead (m : Memory) (start : Address) (data : List (BitVec 8))
    (p : Address) (n : Nat) (grant : m.canRead p n = true) :
    (m.writeBytes start data).canRead p n = true := by
  induction data generalizing m start with
  | nil => exact grant
  | cons byte bytes ih =>
    exact ih (m.write8 start byte) (start + 1#64) (canRead_write8 _ _ _ _ _ grant)

theorem after_copy_readable {base target : Address} {calls : CallWords} {s out : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (done : Completed (copyState s target) out events)
    {p : Address} {n : Nat} (grant : s.mem.canRead p n = true) :
    out.mem.canRead p n = true := by
  rw [after_copy_memory entry done]
  exact writeBytes_canRead _ _ _ _ _ (copyArguments_readable grant)

private theorem writeBytes_canWrite (m : Memory) (start : Address) (data : List (BitVec 8))
    (p : Address) (n : Nat) (grant : m.canWrite p n = true) :
    (m.writeBytes start data).canWrite p n = true := by
  induction data generalizing m start with
  | nil => exact grant
  | cons byte bytes ih =>
    exact ih (m.write8 start byte) (start + 1#64) (by simpa using grant)

theorem after_copy_writable {base target : Address} {calls : CallWords} {s out : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (done : Completed (copyState s target) out events)
    {p : Address} {n : Nat} (grant : s.mem.canWrite p n = true) :
    out.mem.canWrite p n = true := by
  rw [after_copy_memory entry done]
  exact writeBytes_canWrite _ _ _ _ _ (copyArguments_writable grant)

end Discv5.Hash.ARM64
