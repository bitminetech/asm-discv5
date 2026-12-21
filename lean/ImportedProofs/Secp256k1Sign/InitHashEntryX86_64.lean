import ImportedProofs.Secp256k1Sign.InitMountX86_64

namespace Discv5.Hash.X86_64
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (wordAddress)
open EthLib.Cryptography.Hash.Keccak (RC ROUNDS)

structure InitEntry (base sha keccak : Val) (shaWord keccakWord : UInt32) (s : Cpu) (n : Nat)
    (authority : Authority) : Prop where
  regions : WrapperRegions base sha keccak s n
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  wrapper : imageLoaded base s.mem shaWord keccakWord
  linked : CallRelocation base sha keccak shaWord keccakWord
  shaImage : Crypto.X86_64.ImageLoaded sha s.mem
  keccakImage : Crypto.Keccak256.X86_64.loaded keccak s
  keccakConstants : ∀ i : Fin ROUNDS,
    s.mem.readSize .q (wordAddress (keccak + 0x700#64) i.val) = RC[i].toBitVec
  readable : ∀ p, (scope s n base sha keccak).protected p → authority.readable p
  writable : ∀ p, (scope s n base sha keccak).exclusive p → authority.writable p
  executeWrapper : ∀ p, (wrapperBytes base).Contains p → authority.executable p
  executeSHA : ∀ p, (shaBytes sha).Contains p → authority.executable p
  executeKeccak : ∀ p, (keccakBytes keccak).Contains p → authority.executable p

end Discv5.Hash.X86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Hash.X86_64

set_option maxRecDepth 44000
set_option maxHeartbeats 3400000

variable {s : Cpu} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}

def digestLink (l : LinkLayout) (f : Frame) :=
  RecordBuild.X86_64.linkedDigest l (f.target l .build)

theorem hash_address (l : LinkLayout) (f : Frame) :
    f.target l .hash = RecordBuild.X86_64.hashPC l (f.target l .build) := by
  cases l <;> simp only [Frame.target,RecordBuild.X86_64.hashPC,BitVec.add_assoc] <;> rfl

theorem HashSite.loan {auth} (h : HashSite f s c d)
    (a : InitEntry (f.target l .hash) (digestLink l f).sha (digestLink l f).keccak
      (digestLink l f).sh (digestLink l f).kw (invoke l f .hash s) 64 auth) :
    Entry (f.target l .hash) (digestLink l f).sha (digestLink l f).keccak
      (digestLink l f).sh (digestLink l f).kw (invoke l f .hash s) 64 auth := by
  exact {a with
    live := h.sitePC.live, ip := rfl, forward := h.sitePC.direction,
    count := h.len, countBound := by decide}

end Discv5.Init.X86_64
