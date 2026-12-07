import Reference.Discv5ShellNow

namespace Discv5.ShellClock.RISCV64.Linux

/-- A synchronous flags-zero Linux getrandom response for a 32-byte lease.
The returned count and error are public. The bytes are private output.
On error, the bounded list represents any prefix written before failure. -/
inductive RandomReply where
  | copied (data : List UInt8) (within : data.length ≤ 32)
  | error (errno : Nat) (positive : 0 < errno) (bounded : errno ≤ 4095)
      (partialCopy : List UInt8) (within : partialCopy.length ≤ 32)

def RandomReply.bytes : RandomReply → List UInt8
  | .copied data _ => data
  | .error _ _ _ data _ => data

def RandomReply.status : RandomReply → BitVec 64
  | .copied data _ => BitVec.ofNat 64 data.length
  | .error errno .. => -(BitVec.ofNat 64 errno)

def RandomReply.full : RandomReply → Prop
  | .copied data _ => data.length = 32
  | .error .. => False

instance (r : RandomReply) : Decidable r.full := by
  cases r <;> unfold RandomReply.full <;> infer_instance

theorem RandomReply.bytesBounded (reply : RandomReply) : reply.bytes.length ≤ 32 := by
  cases reply <;> assumption

structure Tick where
  now : BitVec 64
  entropy : List UInt8

/-- A numeric zero from shell_now is the native sentinel. A successful
clock sample below one millisecond can also map to this sentinel. -/
def reference (clock : Discv5.ShellNow.Reply) (random : RandomReply) : Except (BitVec 64) Tick :=
  let now := Discv5.ShellNow.reference clock
  if now = 0#64 then .error 8#64
  else if random.full then .ok ⟨now, random.bytes⟩
  else .error 8#64

end Discv5.ShellClock.RISCV64.Linux
