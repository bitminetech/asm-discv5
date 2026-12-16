import ImportedProofs.Discv5PacketEncode.RISCV64CipherUnique
import ImportedProofs.Discv5PacketEncode.RISCV64Run

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Reseed.RISCV64 (PeerWrite)
open Discv5.Bucket.RISCV64 (savedGpr)

open Discv5.PacketSeal.RISCV64 (maskBound sealBound)


variable {peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick : Nat} {t u : Machine} {tr tr' : History}

theorem Execution.unique (left : Execution linked p base l f i text peer tick s tr t)
    (right : Execution linked p base l f i text peer tick s tr' u) : t = u := by
  cases tr <;> cases tr'
  · obtain ⟨_,shape,path⟩ := left
    obtain ⟨_,shape',path'⟩ := right
    exact (path.same_length path' (by rw [shape,shape'])).1
  · obtain ⟨bad,_⟩ := left
    obtain ⟨_,_,ok,_⟩ := right
    rw [ok] at bad
    exact False.elim (bad rfl)
  · obtain ⟨_,_,ok,_⟩ := left
    obtain ⟨bad,_⟩ := right
    rw [ok] at bad
    exact False.elim (bad rfl)
  · obtain ⟨a,ok,_,_,_,_,_,header,plain,wire,exit⟩ := left
    obtain ⟨a',ok',_,_,_,_,_,header',plain',wire',exit'⟩ := right
    cases Except.ok.inj (ok.symm.trans ok')
    cases header_unique header header'
    cases plain.unique plain'
    cases wire.unique wire'
    exact exit.unique exit'

theorem Execution.correct (entry : Entry linked p base l f i text s)
    (copy : Equal Copy.RISCV64.requirements) (store : Equal StoreBE.RISCV64.requirements)
    (run : Execution linked p base l f i text peer tick s tr t) :
    Restored s t ∧ Outcome p l f i text s t := by
  obtain ⟨_,_,other,result⟩ := entry.run copy store peer tick
  cases run.unique other
  exact result

end Discv5.PacketEncode.RISCV64
