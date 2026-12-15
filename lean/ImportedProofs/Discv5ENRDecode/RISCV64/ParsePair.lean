import ImportedProofs.Discv5ENRDecode.RISCV64.ScanPair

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

def malformedTrace (linked : LinkedImage) (s : CPU) :=
  localTrace 17 (Block.at102.trace linked s ++ invalidEvents linked (Block.at102.out linked s))

theorem Lane.malformed (p : Parsed linked x.s input size u) {failure : Rlp.Reference.Status}
    (error : Discv5.RLPDecode.reference .enr input.bytes = .error failure)
    (call : AtZero linked x.s (zeroStart linked x.s))
    (here : x.Here m u) (i : Nat) :
    x.Finish i m (malformedTrace linked u) ∧
      (Block.at102.out linked u).pc = linkedAddress linked + 1004#64 := by
  obtain ⟨run, abi, status, mem⟩ := p.rejected error
  obtain ⟨o, path, live⟩ := run.scheduled x.platform here (peerWindow_length x.env i 17)
  have bad := Portable.malformedRecordReference p.enough p.admitted error
  refine ⟨⟨o, _, .single path, live, abi.pc, abi.stack, abi.restored, status,
    (p.frozen call).same mem, by simp [bad], by simp [bad]⟩, ?_⟩
  have result := p.result
  simp only [Discv5.RLPDecode.Invocation.resultAt, parseRequest, error] at result
  rw [(parser_branch_shape linked u).1, if_neg result.2.1, p.pc, BitVec.add_assoc]
  rfl

theorem Both.parsed (left : AuthHost x) (right : AuthHost y) (regs : x.s.regs = y.s.regs)
    (call : AtZero linked x.s (zeroStart linked x.s))
    (call' : AtZero linked y.s (zeroStart linked y.s))
    (p : Parsed linked x.s input size u) (q : Parsed linked y.s input size u')
    (here : x.Here m u) (here' : y.Here l u') :
    Both x y i j m l (1112803 + pointBudget linked) := by
  cases e : Discv5.RLPDecode.reference .enr input.bytes with
  | ok rows => exact Both.scan left right regs e call call' p q here here'
  | error failure =>
    obtain ⟨one, pc⟩ := Lane.malformed p e call here i
    obtain ⟨two, pc'⟩ := Lane.malformed q e call' here' j
    have sp := ((parser_branch_shape linked u).2.1 2).trans
      ((frame_agree regs p.frame q.frame).trans ((parser_branch_shape linked u').2.1 2).symm)
    refine ⟨malformedTrace linked u, ?_, one, ?_⟩
    · change 17 ≤ 1112803 + pointBudget linked
      omega
    · unfold malformedTrace
      rw [parser_branch_trace linked (p.pc.trans q.pc.symm), invalid_trace linked (pc.trans pc'.symm) sp]
      exact two

structure ParserHost (x : Lane linked input size) : Prop where
  image : Rlp.RISCV64.LinkedImage (parserAddress linked) x.s
  table : ∀ a, (tableRegion x.s).Contains a → x.layout.observed a
  footprint : ∀ ok a, (parsePlace linked x.s).footprint (parseRequest x.s input ok).call a →
    x.layout.observed a

theorem Lane.parse (host : ParserHost x) (enough : 10240 ≤ size)
    (ok : 0 < input.bytes.size ∧ input.bytes.size ≤ 300)
    (call : AtZero linked x.s (zeroStart linked x.s))
    (args : ParserArgs linked x.s input u) (image : Resident linked u)
    (here : x.Here m u) (i : Nat) :
    ∃ o v, x.Path i m (.parse (parseTrace linked x.s input)) o ∧
      (parseTrace linked x.s input).length ≤ 616448 ∧
      x.Here o v ∧ Parsed linked x.s input size v := by
  have entry := parser_admission args x.buffers call enough ok host.image
  obtain ⟨o, v, run, live⟩ := parse_native entry here x.platform (host.footprint ok)
    _ (peerWindow_length x.env i _)
  refine ⟨o, v, .parse run (host.footprint ok), ?_, live,
    run.parsed args x.buffers enough call x.guard.resident image live.view host.table⟩
  exact run.budget.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ok.2 1))

def parseBudget (linked : LinkedImage) := 616448 + (1112803 + pointBudget linked)

theorem Both.parse (left : AuthHost x) (right : AuthHost y) (regs : x.s.regs = y.s.regs)
    (host : ParserHost x) (host' : ParserHost y)
    (ok : 0 < input.bytes.size ∧ input.bytes.size ≤ 300)
    (call : AtZero linked x.s (zeroStart linked x.s))
    (call' : AtZero linked y.s (zeroStart linked y.s))
    (args : ParserArgs linked x.s input u) (args' : ParserArgs linked y.s input u')
    (image : Resident linked u) (image' : Resident linked u')
    (here : x.Here m u) (here' : y.Here l u') : Both x y i j m l (parseBudget linked) := by
  obtain ⟨_, _, path, cost, live, p⟩ := Lane.parse host left.scan.enough ok call args image here i
  obtain ⟨_, _, path', _, live', q⟩ := Lane.parse host' right.scan.enough ok call' args' image' here' j
  have same : parseTrace linked x.s input = parseTrace linked y.s input := by
    simp only [parseTrace, inputBuffer, tableRegion, frameBase, CPU.reg, regs]
  exact Both.prepend path path' (congrArg Trace.parse same)
    (Nat.add_le_add_right cost (1112803 + pointBudget linked))
    (Both.parsed left right regs call call' p q live live')

end Discv5.ENRDecode.RISCV64
