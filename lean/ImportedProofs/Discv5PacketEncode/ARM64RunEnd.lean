import ImportedProofs.Discv5PacketEncode.ARM64CipherUnique
import ImportedProofs.Discv5PacketEncode.ARM64Run

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (stack slot)


variable {peer : Peer (packetScope l f text)} {tick : Nat} {t u : State} {tr tr' : History}

theorem Execution.unique (entry : Entry p calls l f i text s)
    (left : Execution p calls l f i text peer tick s tr t)
    (right : Execution p calls l f i text peer tick s tr' u) : t = u := by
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
    cases header_unique entry.entry.relocations header header'
    cases plain.unique plain'
    cases wire.unique (buffer_sizes entry.w.valid ok) wire'
    exact exit.unique exit'

theorem Execution.correct (entry : Entry p calls l f i text s)
    (copy : Equal Copy.ARM64.requirements) (store : Equal StoreBE.ARM64.requirements)
    (run : Execution p calls l f i text peer tick s tr t) :
    Restored s t ∧ Outcome l f i text s t := by
  obtain ⟨_,_,other,result⟩ := entry.run copy store peer tick
  cases run.unique entry other
  exact result

end Discv5.PacketEncode.ARM64
