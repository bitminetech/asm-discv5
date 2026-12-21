import ImportedProofs.Secp256k1Sign.InitLoadedX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild.Change (window)
open Discv5.Baseline (Address)

set_option maxRecDepth 49000
set_option maxHeartbeats 4400000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel} {s t u v last : Cpu}
    {a : Config} {d : Fn} {z : StageStates} {tr : StageTrace}

variable {j : Journey} {xs : ChildTrace} {exec : Address → Prop}

theorem Recorded.installed (h : Recorded g label s a j xs) (access : Resources g label s a)
    (text : TextLoans g label s a) (initial : Installed p.link exec f.base s)
    {b : Block} (member : b ∈ path (route a)) :
    Installed p.link exec f.base (j b) :=
  ⟨initial.fit,h.loaded access text member,initial.executable⟩

theorem Recorded.fetch (h : Recorded g label s a j xs) (access : Resources g label s a)
    (text : TextLoans g label s a) (initial : Installed p.link exec f.base s)
    {b : Block} (member : b ∈ path (route a)) {n : Nat} {op : Instr}
    (code : (n,op) ∈ Init.X86_64.located p.link b) :
    let pc := f.base + BitVec.ofNat 64 n
    (∀ k < op.len, let addr := pc + BitVec.ofNat 64 k
      canonical addr = true ∧ exec addr) ∧
      decodeChunk (readInstruction (j b).mem pc op.len) = some op :=
  (h.installed access text initial member).fetch b code

end Discv5.Init.X86_64
