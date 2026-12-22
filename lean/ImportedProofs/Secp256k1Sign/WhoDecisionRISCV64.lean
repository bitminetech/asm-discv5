import ImportedProofs.Secp256k1Sign.WhoCompareRISCV64
import ImportedProofs.Secp256k1Sign.WhoLocalFrame
import ImportedProofs.Secp256k1Sign.WhoTailRISCV64

import ImportedProofs.Secp256k1Sign.WhoStoredRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}


open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.RecordChange.RISCV64 (projection)

variable {j : Nat} {side : Party} {u : CPU} {pt qt : Vector UInt8 33}
    {a b : PartySpace} {ev : List Copy.RISCV64.Access}
    {other : TranslatedMemory} {memory} {d : Runtime other memory}
    {m' n' z' : RegisterMachine}

open Discv5.SendMessage (Within)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.Reseed.RISCV64 (projectedCPU projectedMemory)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference
variable {keys keys' : SessionKeys} {sig sig' : ByteArray} {v : CPU} {w w' : RegisterMachine}

open Discv5.PacketEncode.RISCV64 (seqPlacement)
open Discv5.SendMessage.RISCV64 (PrefixEffect)
variable {q : Placement} {area : DrawSpace} {link : Hash.RISCV64.LinkedImage}

variable {tr : List Access}

structure AtSequence (s : CPU) (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (v : CPU) : Prop where
  kept : Intact s i v
  active : Sending s i j v
  pc : v.pc = s.pc + 336
  data : ReadyAttach i pt keys sig v.mem

structure RecordChoice (s : CPU) (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (t : CPU) : Prop where
  kept : Intact s i t
  active : Sending s i j t
  pc : t.pc = s.pc + (if older i then 370 else 390)
  data : Comparing i pt keys sig t.mem

theorem Taken.sequence (h : Taken r p area link i j .suffix 336 u m n tr)
    (ready : ReadySuffix i pt keys sig (ramView p m)) :
    AtSequence r.initial i j pt keys sig (projection layout n u) := by
  have view := h.start.maps.view (s := u) h.live.mapped.regs
  have vld := h.kept.valid
  refine ⟨h.kept,h.active,h.pc,(ready.finish vld h.start.grant.stack h.run.2.2.1).keep vld ?_⟩
  exact fun q hit => (view.ram q (h.start.grant.visible q hit)).symm


theorem AtSequence.updates (h : AtSequence s i j pt keys sig v) :
    (checkRecord v).mem = ((v.mem.write64 (i.layout.header.base + 216) 0).write64
      (i.layout.header.base + 200) 324).write64 (i.layout.header.base + 208) 24 := by
  obtain ⟨pc,mem,_⟩ := prepare_attach v
  unfold checkRecord
  generalize attachArgs.foldl (fun q i => i.step q) v = z at *
  have ip : z.pc = s.pc + 366 := by rw [pc,h.pc,BitVec.add_assoc];rfl
  rw [sequence_check z s.pc ip]
  change z.mem = _
  rw [mem,h.active.header]


theorem AtSequence.decide_record (h : AtSequence s i j pt keys sig v)
    (free : ∀ b < 104, ¬held i (frameSP s + BitVec.ofNat 64 b)) :
    RecordChoice s i j pt keys sig (checkRecord v) := by
  have valid := h.kept.valid
  obtain ⟨active,data,pos⟩ := h.active.compare h.pc valid h.data
  refine ⟨h.kept.local_write free ?_,active,pos,data⟩
  intro q away
  have update := h.updates
  exact (congrArg (fun m : Arm64.Memory => m.read8 q) update).trans
    (Crypto.ARM64.Imported.read8_of_cell q (record_frame (m := v.mem) valid away))

end Discv5.OnWhoareyou.RISCV64
