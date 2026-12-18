import ImportedProofs.Discv5OnMessagePacket.RISCV64Lookup
import Equal.Discv5MessageDecryptRISCV64
import ImportedProofs.Discv5OnMessagePacket.Handoff
import ImportedProofs.Discv5OnMessagePacket.RISCV64OpenEntry

import ImportedProofs.Discv5OnMessagePacket.OpenKeep

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open SendMessage (Layout)
open Discv5.OnMessagePacket (packetList Decoded Encrypted Outcome attempt outcome)

open OnMessagePacket (Retained OpenKeep callSP retained_outside)
open PacketEncode.RISCV64 (ramView)
open Discv5.Bucket.RISCV64 (Placement)

theorem open_held {l : Layout} {s t : RegisterMachine} {p : Discv5.Bucket.RISCV64.Placement}
    {ordinary : Addr → Prop}
    (loan : ∀ q, Retained l q → ¬l.plaintext.Contains q → ¬ordinary (p.physical q))
    (frame : RAMFrame ordinary s t) :
    OpenKeep l (ramView p s) (ramView p t) :=
  fun q h out => congrArg (fun z => Option.getD z 0) (frame _ (loan q h out))

theorem open_outcome {l : Layout} {i : OnMessagePacket.Input} {k : Nat}
    {p : Discv5.Bucket.RISCV64.Placement} {layout : TranslatedMemory}
    {t : RegisterMachine} {s : CPU} {d : SendMessage.Input}
    (v : l.Valid d) (hit : OnMessagePacket.session i = some k)
    (native : VirtualState layout t s)
    (map : ∀ q, p.physical q = layout.backing q)
    (observed : ∀ q, l.plaintext.Contains q → layout.observed q)
    (result : Outcome l i k (s.reg 10) s.mem) :
    Outcome l i k (s.reg 10) (ramView p t) := by
  apply result.transfer
  refine ⟨(OnMessagePacket.decrypt_regions v hit).destination.1,?_⟩
  intro q h
  have eq := native.ram q (observed q h)
  rw [← map] at eq
  exact eq

end Discv5.MessageDecrypt.RISCV64
