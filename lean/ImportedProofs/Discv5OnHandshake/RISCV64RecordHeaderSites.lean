import ImportedProofs.Discv5OnHandshake.RISCV64RecordPhysical

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.Reference (ByteList)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length peerWindow_append)

set_option maxRecDepth 38000
set_option maxHeartbeats 3600000

variable {s t u v : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start mid out : RegisterMachine}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat}
  {groups : List (List Access)} {i n : Nat} {stop base : Addr} {es : List Access}
  {peers : List (Option (PeerWrite layout ram))}

private theorem header_retirement (m out : RegisterMachine) (width : Nat) (op : instruction)
    (meaning : executeSupported op = Discv5.RLPHeader.RISCV64.executeLeaf op)
    (retired : (Discv5.RLPHeader.RISCV64.retireDecoded width op).run m = .ok true out) :
    (retireScalar width op).run m = .ok true out := by
  simp only [retireScalar, Discv5.RLPHeader.RISCV64.retireDecoded, meaning, SailPort.run_bind] at retired ⊢
  cases read : (get_arch_pc ()).run m with
  | error err state =>
    rw [read] at retired
    cases retired
  | ok pc state =>
    simp only [read] at retired ⊢
    cases next : (set_next_pc (pc + BitVec.ofNat 64 width)).run state with
    | error err failed =>
      rw [next] at retired
      cases retired
    | ok _ before =>
      simp only [next] at retired ⊢
      cases response : (Discv5.RLPHeader.RISCV64.executeLeaf op).run before with
      | error err failed =>
        rw [response] at retired
        cases retired
      | ok result after =>
        simp only [response] at retired ⊢
        cases result <;> simp only [SailPort.run_pure, SailPort.run_bind] at retired ⊢
        all_goals first | exact retired | cases retired

theorem retire_header_site {m out : RegisterMachine} {site : Discv5.RLPHeader.RISCV64.Site}
    (member : site ∈ Discv5.RLPHeader.RISCV64.sites)
    (retired : (Discv5.RLPHeader.RISCV64.retireDecoded site.encoding.width site.instr).run m = .ok true out) :
    (retireScalar site.encoding.width site.instr).run m = .ok true out := by
  simp only [Discv5.RLPHeader.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact retired | exact header_retirement _ _ _ _ rfl retired

theorem replay_header_step {m out : RegisterMachine} {site : Discv5.RLPHeader.RISCV64.Site}
    (member : site ∈ Discv5.RLPHeader.RISCV64.sites)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (fetched : (fetch ()).run m = .ok site.encoding.fetchResult m)
    (decoded : site.encoding.decode.run m = .ok site.instr m)
    (retired : (Discv5.RLPHeader.RISCV64.retireDecoded site.encoding.width site.instr).run m = .ok true out) :
    stepScalar.run m = .ok (some site.instr) out := by
  have parsed : decodeFetched m site.encoding.fetchResult = some (site.encoding.width, .ok site.instr m) := by
    cases shape : site.encoding <;>
      simpa [shape, Discv5.RLPHeader.RISCV64.Encoding.fetchResult, Discv5.RLPHeader.RISCV64.Encoding.width, Discv5.RLPHeader.RISCV64.Encoding.decode, decodeFetched] using decoded
  apply stepScalar_of_fetch fetched parsed compressed
  exact retire_header_site member retired

end Discv5.ENRDecode.RISCV64
