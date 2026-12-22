import ImportedProofs.Secp256k1Sign.WhoCompareARM64
import ImportedProofs.Secp256k1Sign.WhoLocalFrame
import ImportedProofs.Secp256k1Sign.WhoTailARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Random.ARM64
open Discv5.SendMessage (Generator Within)

set_option maxRecDepth 32000
set_option maxHeartbeats 2100000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}

variable {site : Sample} {off : BitVec 64}




variable {sha copy : BitVec 64} {calls : BranchWords} {tr : List InstructionObservation}


open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}

structure CompareAccess (v : State) : Prop where
  access0 : v.mem.canWrite (v.readReg64 .x21 + 216) 8 = true
  access1 : (v.mem.write64 (v.readReg64 .x21 + 216) 0).canWrite (v.readReg64 .x21 + 200) 8 = true
  access2 : ((v.mem.write64 (v.readReg64 .x21 + 216) 0).write64 (v.readReg64 .x21 + 200) 324).canWrite (v.readReg64 .x21 + 208) 8 = true
  access3 : (((v.mem.write64 (v.readReg64 .x21 + 216) 0).write64 (v.readReg64 .x21 + 200) 324).write64 (v.readReg64 .x21 + 208) 24).canRead (v.readReg64 (.gpr 28) + 224) 8 = true
  access4 : (((v.mem.write64 (v.readReg64 .x21 + 216) 0).write64 (v.readReg64 .x21 + 200) 324).write64 (v.readReg64 .x21 + 208) 24).canRead (v.readReg64 .x20 + 104) 8 = true

structure AtSequence (s : State) (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (v : State) : Prop where
  kept : Intact s i v
  active : Sending s i j v
  pc : v.pc = s.pc + 360
  data : ReadyAttach i pt keys sig v.mem

structure RecordChoice (s : State) (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (t : State) : Prop where
  kept : Intact s i t
  active : Sending s i j t
  pc : t.pc = s.pc + (if older i then 400 else 420)
  data : Comparing i pt keys sig t.mem

theorem Taken.sequence (h : Taken l s i j .suffix 360 sha copy calls u v tr)
    (ready : ReadySuffix i pt keys sig u.mem) : AtSequence s i j pt keys sig v :=
  ⟨h.kept,h.active,h.pc,ready.finish h.kept.valid h.start.sub h.run.2.1⟩


theorem AtSequence.updates (h : AtSequence s i j pt keys sig v)
    (g : CompareAccess v) :
    (checkRecord v).mem = ((v.mem.write64 (i.layout.header.base + 216) 0).write64
      (i.layout.header.base + 200) 324).write64 (i.layout.header.base + 208) 24 := by
  obtain ⟨pc,_,mem,_⟩ := prepare_attach v g.access0 g.access1 g.access2 g.access3 g.access4
  unfold checkRecord
  generalize runDecoded attachArgs v = z at *
  have ip : z.pc = s.pc + 392 := by rw [pc,h.pc,BitVec.add_assoc];rfl
  rw [(sequence_check z s.pc ip).2.2.2.1,mem,h.active.header]


theorem AtSequence.decide_record (h : AtSequence s i j pt keys sig v)
    (g : CompareAccess v) :
    RecordChoice s i j pt keys sig (checkRecord v) := by
  have valid := h.kept.valid
  obtain ⟨active,data,pos⟩ := h.active.compare h.pc valid h.data g.access0 g.access1 g.access2 g.access3 g.access4
  refine ⟨h.kept.local_write ?_,active,pos,data⟩
  intro q away
  have update := h.updates g
  exact (congrArg (fun m : Arm64.Memory => m.cells q) update).trans
    (record_frame (m := v.mem) valid away)

end Discv5.OnWhoareyou.ARM64
