import ImportedProofs.Discv5ENRDecode.RISCV64.IdentityPair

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

def pointTrace (linked : LinkedImage) (s : CPU) (gs : List (List Access)) :=
  Trace.point (pointPlan linked s) gs (plan858 linked)

theorem point_same (regs : s.regs = t.regs) (linked : LinkedImage) (gs : List (List Access)) :
    pointTrace linked s gs = pointTrace linked t gs := by
  simp only [pointTrace, pointPlan, plan842, CPU.reg, regs]

theorem Lane.point (host : AuthHost x) (scan : Scanned linked x.s u a input rows)
    (res : ScanResult x.s a input rows u.mem record key) (here : x.Here m a) (i : Nat) :
    ∃ out v, Point.Arguments linked x.s (pointEntry linked a) ∧
      publishedKey x.s (pointEntry linked a).mem = key.data.toList ∧
      Discv5.Imported.Secp256k1Decompress.RISCV64.CallableEntry (pointEntry linked a) ∧
      x.Here out v ∧ PointOutcome linked x.s a v input size rows record key ∧
      ∀ alt w, Point.Path (pointEntry linked a) alt w →
        alt.length ≤ stepBound ∧ x.Path i m (pointTrace linked x.s alt) out := by
  obtain ⟨gs, cost, args, bytes, entry, run⟩ := scan.decompress res host.scan host.point here
  obtain ⟨out, v, _, live, final, again⟩ := run _ _ _ (peerWindow_length x.env i 4)
    (peerWindow_length x.env (i + 4) gs.length) (peerWindow_length x.env (i + 4 + gs.length) 1)
  refine ⟨out, v, args, bytes, entry, live, final, ?_⟩
  intro alt w path
  obtain ⟨len, pass⟩ := again alt w path
  rw [peerWindow_three, ← len] at pass
  exact ⟨len ▸ cost, .point pass⟩

def pointBudget (linked : LinkedImage) := 4 + stepBound + 1 + identityBudget linked

theorem Both.point (left : AuthHost x) (right : AuthHost y) (regs : x.s.regs = y.s.regs)
    (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows) (small : input.bytes.size ≤ 300)
    (blank : BlankOutput x.s u.mem) (blank' : BlankOutput y.s u'.mem)
    (h : Scanned linked x.s u a input rows) (h' : Scanned linked y.s u' a' input rows)
    (here : x.Here m a) (here' : y.Here l a') : Both x y i j m l (pointBudget linked) := by
  obtain ⟨record, key, res⟩ := h.outputs x.buffers parsed
  obtain ⟨rec', key', res'⟩ := h'.outputs y.buffers parsed
  obtain ⟨rfl, rfl⟩ := res.required.unique res'.required
  obtain ⟨_, _, args, bytes, entry, live, final, again⟩ := Lane.point left h res here i
  obtain ⟨_, _, args', bytes', entry', live', final', again'⟩ := Lane.point right h' res' here' j
  obtain ⟨gs, w, w', p, q⟩ := Point.paired entry entry' (args.common args' regs bytes bytes')
  obtain ⟨limit, path⟩ := again gs w p
  obtain ⟨_, path'⟩ := again' gs w' q
  have cost : (pointTrace linked x.s gs).steps + identityBudget linked ≤ pointBudget linked := by
    change 4 + gs.length + 1 + identityBudget linked ≤ 4 + stepBound + 1 + identityBudget linked
    omega
  exact Both.prepend path path' (point_same regs linked gs) cost
    (Both.identity left right regs ⟨small, parsed, h.shape, _, res, blank⟩
      ⟨small, parsed, h'.shape, _, res', blank'⟩ final final' live live')

end Discv5.ENRDecode.RISCV64
