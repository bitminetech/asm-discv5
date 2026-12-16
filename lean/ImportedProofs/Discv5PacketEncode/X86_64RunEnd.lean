import ImportedProofs.Discv5PacketEncode.X86_64CipherUnique
import ImportedProofs.Discv5PacketEncode.X86_64Run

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


variable {peer : Peer (packetScope l f text)} {tick : Nat} {t u : Cpu} {tr tr' : History}

theorem Execution.unique (entry : Entry p calls g auth l f i text s)
    (left : Execution p calls g auth l f i text peer tick s tr t)
    (right : Execution p calls g auth l f i text peer tick s tr' u) : t = u := by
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

theorem Execution.correct (entry : Entry p calls g auth l f i text s)
    (copy : Equal Copy.X86_64.requirements) (store : Equal StoreBE.X86_64.requirements)
    (run : Execution p calls g auth l f i text peer tick s tr t) :
    Restored s t ∧ Outcome l f i text s t := by
  obtain ⟨_,_,other,result⟩ := entry.run copy store peer tick
  cases run.unique entry other
  exact result

end Discv5.PacketEncode.X86_64
