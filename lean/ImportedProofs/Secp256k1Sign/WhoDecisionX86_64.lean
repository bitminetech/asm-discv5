import ImportedProofs.Secp256k1Sign.WhoCompareX86_64
import ImportedProofs.Secp256k1Sign.WhoLocalFrame
import ImportedProofs.Secp256k1Sign.WhoTailX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView Event)
open Discv5.Random.X86_64
open Discv5.SendMessage (Generator Within)

set_option maxRecDepth 32000
set_option maxHeartbeats 2100000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}

variable {site : Sample} {off : BitVec 64}


open Crypto.HMACSHA256.X86_64 (savedBase)

variable {sha : Val} {d : UInt32} {auth owner : Crypto.Baseline.Authority} {tr : List Event}


open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}

open Crypto.X86_64 (byteView_read byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)

structure AtSequence (s : Cpu) (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (v : Cpu) : Prop where
  kept : Intact s i v
  active : Sending s i j v
  pc : v.rip = s.rip + 376
  data : ReadyAttach i pt keys sig (byteView v.mem)

structure RecordChoice (s : Cpu) (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (t : Cpu) : Prop where
  kept : Intact s i t
  active : Sending s i j t
  pc : t.rip = s.rip + (if older i then 420 else 455)
  data : Comparing i pt keys sig (byteView t.mem)

theorem Taken.sequence (h : Taken l s i j .suffix 376 sha d auth u v tr)
    (ready : ReadySuffix i pt keys sig (byteView u.mem)) : AtSequence s i j pt keys sig v :=
  ⟨h.kept,h.active,h.pc,ready.finish h.kept.valid h.start.sub h.run.2.1⟩


theorem AtSequence.updates (h : AtSequence s i j pt keys sig v)
    (ok : canonical (s.rip + 455) = true) :
    (byteView (checkRecord v).mem) = (((byteView v.mem).write64 (i.layout.header.base + 216) 0).write64
      (i.layout.header.base + 200) 324).write64 (i.layout.header.base + 208) 24 := by
  obtain ⟨pc,live,_,mem,_⟩ := prepare_attach v h.active.live
  unfold checkRecord
  generalize execute attachArgs v = z at *
  have ip : z.rip = s.rip + 414 := by rw [pc,h.pc,BitVec.add_assoc];rfl
  rw [(sequence_check z s.rip live ip ok).2.1,mem,byteView_write64,byteView_write64,byteView_write64,
    show v.regs.get .r12 = _ from h.active.header]


theorem AtSequence.decide_record (h : AtSequence s i j pt keys sig v)
    (ok : canonical (s.rip + 455) = true) :
    RecordChoice s i j pt keys sig (checkRecord v) := by
  have valid := h.kept.valid
  obtain ⟨active,data,pos⟩ := h.active.compare h.pc valid h.data ok
  refine ⟨h.kept.local_write ?_,active,pos,data⟩
  intro q away
  have update := h.updates ok
  exact (congrArg (fun m : Arm64.Memory => m.read8 q) update).trans
    (Crypto.ARM64.Imported.read8_of_cell q (record_frame (m := (byteView v.mem)) valid away))

end Discv5.OnWhoareyou.X86_64
