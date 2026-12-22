import ImportedProofs.Secp256k1Sign.DatagramReset

namespace Discv5.OnDatagram

open Arm64 (Memory)

def nextBlock (i : Input) : Block :=
  match reference i with
  | none => .exit
  | some d => .call d.destination.edge

/-- The handler reads an empty message descriptor. Failed decoding
    bypasses that store and transfers control to the common epilogue. -/
def afterStatus (i : Input) (m : Memory) (p : Word) : Memory :=
  match reference i with
  | none => m
  | some _ => reset m p

theorem success_status {i : Input} {d : Delivery} (yes : reference i = some d) :
    status i = 0 := by rw [status,yes]; rfl

theorem block_success {i : Input} {d : Delivery} {b : Buffers} {pc back sp : Word} {m : Memory}
    (yes : reference i = some d) (flag : Flag (b.decoder pc back sp) i m) :
    nextBlock i = .call (fromFlag (m.read64 (b.scratch+168))).edge := by
  rw [nextBlock,yes,flag.select yes]

theorem next_public {i j : Input} (h : Public i j) : nextBlock i = nextBlock j := by
  have same := h.flag
  unfold nextBlock
  cases a : reference i <;> cases b : reference j <;> simp [a,b] at same
  · rfl
  · exact congrArg (fun dst : Handler => Block.call dst.edge) same

theorem ready_message {i : Input} {d : Delivery} (yes : reference i = some d)
    (m : Memory) (p : Word) :
    Crypto.HMACSHA256.EncodedByteList (afterStatus i m p) (p+5472) ⟨1304,24,ByteArray.empty⟩ := by
  rw [afterStatus,yes]
  exact reset_empty m p

end Discv5.OnDatagram
