import ImportedProofs.Discv5ENRDecode.RISCV64.Terminal

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Rlp.Reference (Record)
open EthLib.Networking.Enr (Enr)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length peerWindow_append)
variable {s t u v a : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start mid out : RegisterMachine}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat} {record : Enr} {key : ByteArray}
  {groups : List (List Access)} {d : Decision} {n : Nat}

open AES128GHASH.RV64 (octets)
open Discv5.Imported.Secp256k1Decompress.RISCV64 (stepBound)
open Discv5.Imported.Secp256k1Verify.RISCV64 (acceptedBound)

variable {x y : Lane linked input size} {i j k b : Nat} {l r : RegisterMachine} {tr tr' : Trace}
  {a' u' t' v' : CPU} {initial initial' : Memory}

theorem frame_agree (regs : x.s.regs = y.s.regs)
    (left : ExitFrame x.s u) (right : ExitFrame y.s v) : u.reg 2 = v.reg 2 := by
  rw [left.stack, right.stack]
  simp only [frameBase, CPU.reg, regs]

theorem Both.invalid (regs : x.s.regs = y.s.regs)
    (left : x.Here m u) (right : y.Here l v)
    (im : Resident linked u) (im' : Resident linked v)
    (pc : u.pc = linkedAddress linked + 1004#64) (pc' : v.pc = linkedAddress linked + 1004#64)
    (f : ExitFrame x.s u) (f' : ExitFrame y.s v) (fr : Frozen x.s u) (fr' : Frozen y.s v)
    (bad : reference size input.bytes = .invalidRecord) : Both x y i j m l 16 := by
  refine ⟨_, Nat.le_refl _, x.invalid i left im pc f fr bad, ?_⟩
  rw [invalid_trace linked (pc.trans pc'.symm) (frame_agree regs f f')]
  exact y.invalid j right im' pc' f' fr' bad

structure DataReady (x : Lane linked input size) (rows : Array Record)
    (record : Enr) (key : ByteArray) (a : CPU) : Prop where
  small : input.bytes.size ≤ 300
  parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows
  shape : Portable.acceptedPrefix input.bytes rows
  result : ∃ initial, ScanResult x.s a input rows initial record key ∧ BlankOutput x.s initial

theorem Both.result (regs : x.s.regs = y.s.regs)
    (data : DataReady x rows record key a) (data' : DataReady y rows record key a')
    (left : x.Here m u) (right : y.Here l v)
    (fin : AuthOutcome linked x.s a u input size rows record key)
    (fin' : AuthOutcome linked y.s a' v input size rows record key) :
    Both x y i j m l 16 := by
  have p := fin.state
  have q := fin'.state
  rcases fin.branch with ⟨pc, no⟩ | ⟨pc, zero, bytes, yes, published⟩ <;>
    rcases fin'.branch with ⟨pc', no'⟩ | ⟨pc', zero', bytes', yes', published'⟩
  · exact Both.invalid regs left right p.reading.image q.reading.image pc pc' p.frame q.frame p.frozen q.frozen no
  · cases no.symm.trans yes'
  · cases no'.symm.trans yes
  · obtain ⟨_, res, empty⟩ := data.result
    obtain ⟨_, res', empty'⟩ := data'.result
    have ok := published.publish res x.buffers empty data.small data.parsed data.shape yes
    have ok' := published'.publish res' y.buffers empty' data'.small data'.parsed data'.shape yes'
    refine ⟨localTrace 15 (returnEvents linked u), Nat.le_succ 15,
      x.accept i left p.reading.image pc p.frame p.frozen zero yes ok, ?_⟩
    rw [return_trace linked (pc.trans pc'.symm) (frame_agree regs p.frame q.frame)]
    exact y.accept j right q.reading.image pc' q.frame q.frozen zero' yes' ok'

end Discv5.ENRDecode.RISCV64
