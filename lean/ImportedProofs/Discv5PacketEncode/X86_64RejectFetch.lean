import ImportedProofs.Discv5PacketEncode.X86_64CheckFetch

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
variable {auth : Crypto.Baseline.Authority}


variable {t u v : Cpu} {i' : Input}

private theorem same_exit {choice : Choice}
    (place : s.rip = u.rip)
    (start : t.rip = v.rip)
    : fetches (rejectionOps s t choice) =
      fetches (rejectionOps u v choice) := by
  cases s; cases u; dsimp only at place; cases place
  cases t; cases v; dsimp only at start; cases start
  unfold rejectionOps
  split <;> rfl

theorem rejection_fetches
    (entry : Entry p calls g auth l f i text s) (entry' : Entry p calls g auth l f i' text u)
    (place : s.rip = u.rip)
    (choice : l.statusChoice i = l.statusChoice i') :
    fetches (rejectionOps s (checkedState l s i) (l.statusChoice i)) =
      fetches (rejectionOps u (checkedState l u i') (l.statusChoice i')) := by
  have first := (entry_contract entry.w.valid entry.entry entry.data).2.1.pc
  have second := (entry_contract entry'.w.valid entry'.entry entry'.data).2.1.pc
  rw [place,choice] at first
  rw [choice]
  exact same_exit place (first.trans second.symm)

end Discv5.PacketEncode.X86_64
