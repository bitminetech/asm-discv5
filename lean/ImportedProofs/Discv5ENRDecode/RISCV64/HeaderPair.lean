import ImportedProofs.Discv5ENRDecode.RISCV64.HashPair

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

open Discv5.RLPHeader.RISCV64 (callTrace)

def suffixTrace (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record)
    (m : RegisterMachine) : Trace :=
  .join (.header (callTrace m (headerAddress linked)))
    (.join (localTrace 3 (suffixPlan linked).obs)
      (.scan [.move (wireAddr s input (contentStart rows))
        (scratchPtr s (suffixSlot input.bytes rows)) (contentSize input.bytes rows)]))

theorem suffix_same (regs : s.regs = t.regs)
    (h : HeaderCall.Arguments linked s input rows m)
    (h' : HeaderCall.Arguments linked t input rows l) :
    suffixTrace linked s input rows m = suffixTrace linked t input rows l := by
  simp only [suffixTrace, callTrace, h.dest, h.length, h.kind, h'.dest, h'.length,
    h'.kind, wireAddr, scratchPtr, CPU.reg, regs]

theorem Lane.suffix (host : AuthHost x) (data : DataReady x rows record key a)
    (h : BeforeHeader linked x.s t u input rows record) (here : x.Here m u) (i : Nat) :
    ∃ out v, x.Path i m (suffixTrace linked x.s input rows m) out ∧
      (suffixTrace linked x.s input rows m).steps ≤ 1731 ∧ x.Here out v ∧
      Signed linked x.s t v input rows record := by
  obtain ⟨_, res, _⟩ := data.result
  let n := (callTrace m (headerAddress linked)).length
  obtain ⟨_, _, o, v, h1, h2, h3, live, done⟩ :=
    h.finish host.header host.moves host.scan here data.parsed data.shape data.small res.required
      _ _ _ (peerWindow_length x.env i n) (peerWindow_length x.env (i + n) 3)
      (peerWindow_length x.env (i + n + 3) (7 * contentSize input.bytes rows + 2))
  refine ⟨o, v, .join (.header h1 host.header.text
    (fun a hit => host.header.data a ((HeaderCall.params h.args here.view).inside data.small hit))) (.join (.single h2) (.move h3)), ?_, live, done⟩
  change n + (3 + (7 * contentSize input.bytes rows + 2)) ≤ _
  have head : n ≤ 74 := h1.bound
  have content := content_small (rows := rows) data.small
  omega

def digestBudget (linked : LinkedImage) := 6 + (HashCall.limit linked + (acceptedBound + 26))

theorem Both.suffix (left : AuthHost x) (right : AuthHost y) (regs : x.s.regs = y.s.regs)
    (data : DataReady x rows record key a) (data' : DataReady y rows record key a')
    (id : HashCall.Identified linked x.s a t input rows record key)
    (id' : HashCall.Identified linked y.s a' t' input rows record key)
    (h : BeforeHeader linked x.s t u input rows record) (h' : BeforeHeader linked y.s t' u' input rows record)
    (here : x.Here m u) (here' : y.Here l u') :
    Both x y i j m l (1731 + digestBudget linked) := by
  obtain ⟨_, _, path, cost, live, done⟩ := Lane.suffix left data h here i
  obtain ⟨_, _, path', _, live', done'⟩ := Lane.suffix right data' h' here' j
  have eq := suffix_same regs (HeaderCall.params h.args here.view) (HeaderCall.params h'.args here'.view)
  exact Both.prepend path path' eq (Nat.add_le_add_right cost (digestBudget linked))
    (Both.digest left right regs data data' id id' done done' live live')

end Discv5.ENRDecode.RISCV64
