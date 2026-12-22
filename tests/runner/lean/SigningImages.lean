import Models.Discv5OnWhoareyouImage
import Models.Discv5OnDatagramImage
import Models.Discv5StepImage
import Models.Discv5Init
import Models.Discv5RecordChange
import Models.Discv5IDSignArchive
import Models.Discv5RecordBuild
import Models.Discv5OnWhoareyou
import Models.Secp256k1SignImage
import Models.Secp256k1VerifyImage
import Models.Secp256k1PublicKeyImage
import Models.Secp256k1ECDHImage
import Models.Secp256k1DecompressImage
import Models.HMACEntryProfiles
import Models.HMACKeyProfiles
import Models.HMACFinishProfiles
import Models.ARM64SHA256Image
import Models.X86SHA256Image
import Models.RISCV64SHA256Image

/- The core ABI and object order are shared across the three operating
   systems. The supplier names this displacement layout ".linux". The
   artifact check must match all instructions and offsets in each executable. -/
open Crypto.Secp256k1 Crypto.HMACSHA256

private def bytes (xs : List (Array UInt8)) : Array UInt8 :=
  xs.foldl (· ++ ·) #[]

private def emit (isa symbol : String) (image : Array UInt8) : IO Unit :=
  IO.println (isa ++ " " ++ symbol ++ " " ++ String.intercalate " " (image.toList.map toString))

private def nodeWrappers : IO Unit := do
  emit "arm64" "discv5_on_whoareyou.linux.archive" (Discv5.OnWhoareyou.ARM64.archiveBytes false false).toArray
  emit "arm64" "discv5_on_whoareyou.unixRunner" (Discv5.OnWhoareyou.ARM64.bytes .unixRunner).toArray
  emit "arm64" "discv5_on_whoareyou.linuxNode" (Discv5.OnWhoareyou.ARM64.bytes .linuxNode).toArray
  emit "arm64" "discv5_on_whoareyou.macos.archive" (Discv5.OnWhoareyou.ARM64.archiveBytes false true).toArray
  emit "arm64" "discv5_on_whoareyou.macosNode" (Discv5.OnWhoareyou.ARM64.bytes .macosNode).toArray
  emit "arm64" "discv5_on_whoareyou.windows.archive" (Discv5.OnWhoareyou.ARM64.archiveBytes true false).toArray
  emit "arm64" "discv5_on_whoareyou.windows" (Discv5.OnWhoareyou.ARM64.bytes .windows).toArray
  emit "x86_64" "discv5_on_whoareyou.linux.archive" (Discv5.OnWhoareyou.X86_64.archiveBytes false).toArray
  emit "x86_64" "discv5_on_whoareyou.unixRunner" (Discv5.OnWhoareyou.X86_64.bytes .unixRunner).toArray
  emit "x86_64" "discv5_on_whoareyou.linuxNode" (Discv5.OnWhoareyou.X86_64.bytes .linuxNode).toArray
  emit "x86_64" "discv5_on_whoareyou.macos.archive" (Discv5.OnWhoareyou.X86_64.archiveBytes true).toArray
  emit "x86_64" "discv5_on_whoareyou.macosNode" (Discv5.OnWhoareyou.X86_64.bytes .macosNode).toArray
  emit "x86_64" "discv5_on_whoareyou.windows.archive" (Discv5.OnWhoareyou.X86_64.archiveBytes true).toArray
  emit "x86_64" "discv5_on_whoareyou.windows" (Discv5.OnWhoareyou.X86_64.bytes .windows).toArray
  emit "riscv64" "discv5_on_whoareyou.archive" (Discv5.OnWhoareyou.RISCV64.archiveBytes).toArray
  emit "riscv64" "discv5_on_whoareyou.linuxRunner" (Discv5.OnWhoareyou.RISCV64.bytes .linuxRunner).toArray
  emit "riscv64" "discv5_on_whoareyou.linuxNode" (Discv5.OnWhoareyou.RISCV64.bytes .linuxNode).toArray
  emit "arm64" "discv5_on_datagram.linux.archive" (Discv5.OnDatagram.ARM64.archiveBytes false false).toArray
  emit "arm64" "discv5_on_datagram.unixRunner" (Discv5.OnDatagram.ARM64.bytes .unixRunner).toArray
  emit "arm64" "discv5_on_datagram.linuxNode" (Discv5.OnDatagram.ARM64.bytes .linuxNode).toArray
  emit "arm64" "discv5_on_datagram.macos.archive" (Discv5.OnDatagram.ARM64.archiveBytes false true).toArray
  emit "arm64" "discv5_on_datagram.macosNode" (Discv5.OnDatagram.ARM64.bytes .macosNode).toArray
  emit "arm64" "discv5_on_datagram.windows.archive" (Discv5.OnDatagram.ARM64.archiveBytes true false).toArray
  emit "arm64" "discv5_on_datagram.windows" (Discv5.OnDatagram.ARM64.bytes .windows).toArray
  emit "x86_64" "discv5_on_datagram.linux.archive" (Discv5.OnDatagram.X86_64.archiveBytes false).toArray
  emit "x86_64" "discv5_on_datagram.unixRunner" (Discv5.OnDatagram.X86_64.bytes .unixRunner).toArray
  emit "x86_64" "discv5_on_datagram.linuxNode" (Discv5.OnDatagram.X86_64.bytes .linuxNode).toArray
  emit "x86_64" "discv5_on_datagram.macos.archive" (Discv5.OnDatagram.X86_64.archiveBytes true).toArray
  emit "x86_64" "discv5_on_datagram.macosNode" (Discv5.OnDatagram.X86_64.bytes .macosNode).toArray
  emit "x86_64" "discv5_on_datagram.windows.archive" (Discv5.OnDatagram.X86_64.archiveBytes true).toArray
  emit "x86_64" "discv5_on_datagram.windows" (Discv5.OnDatagram.X86_64.bytes .windows).toArray
  emit "riscv64" "discv5_on_datagram.archive" (Discv5.OnDatagram.RISCV64.archiveBytes).toArray
  emit "riscv64" "discv5_on_datagram.linuxRunner" (Discv5.OnDatagram.RISCV64.bytes .linuxRunner).toArray
  emit "riscv64" "discv5_on_datagram.linuxNode" (Discv5.OnDatagram.RISCV64.bytes .linuxNode).toArray
  emit "arm64" "discv5_step.linux.archive" (Discv5.Step.ARM64.archiveBytes false).toArray
  emit "arm64" "discv5_step.unixRunner" (Discv5.Step.ARM64.bytes .unixRunner).toArray
  emit "arm64" "discv5_step.linuxNode" (Discv5.Step.ARM64.bytes .linuxNode).toArray
  emit "arm64" "discv5_step.macos.archive" (Discv5.Step.ARM64.archiveBytes false).toArray
  emit "arm64" "discv5_step.macosNode" (Discv5.Step.ARM64.bytes .macosNode).toArray
  emit "arm64" "discv5_step.windows.archive" (Discv5.Step.ARM64.archiveBytes true).toArray
  emit "arm64" "discv5_step.windows" (Discv5.Step.ARM64.bytes .windows).toArray
  emit "x86_64" "discv5_step.linux.archive" (Discv5.Step.X86_64.archiveBytes false).toArray
  emit "x86_64" "discv5_step.unixRunner" (Discv5.Step.X86_64.bytes .unixRunner).toArray
  emit "x86_64" "discv5_step.linuxNode" (Discv5.Step.X86_64.bytes .linuxNode).toArray
  emit "x86_64" "discv5_step.macos.archive" (Discv5.Step.X86_64.archiveBytes true).toArray
  emit "x86_64" "discv5_step.macosNode" (Discv5.Step.X86_64.bytes .macosNode).toArray
  emit "x86_64" "discv5_step.windows.archive" (Discv5.Step.X86_64.archiveBytes true).toArray
  emit "x86_64" "discv5_step.windows" (Discv5.Step.X86_64.bytes .windows).toArray
  emit "riscv64" "discv5_step.archive" (Discv5.Step.RISCV64.archiveBytes).toArray
  emit "riscv64" "discv5_step.linuxRunner" (Discv5.Step.RISCV64.bytes .linuxRunner).toArray
  emit "riscv64" "discv5_step.linuxNode" (Discv5.Step.RISCV64.bytes .linuxNode).toArray

def main : IO Unit := do
  nodeWrappers
  emit "arm64" "discv5_init.pool" Discv5.Init.labels.toArray
  emit "arm64" "discv5_init.linux.archive" (Discv5.Init.ARM64.archiveBytes false).toArray
  emit "arm64" "discv5_init.linuxNode" (Discv5.Init.ARM64.bytes .linuxNode).toArray
  emit "arm64" "discv5_init.unixRunner" (Discv5.Init.ARM64.bytes .unixRunner).toArray
  emit "arm64" "discv5_init.macos.archive" (Discv5.Init.ARM64.archiveBytes false).toArray
  emit "arm64" "discv5_init.macosNode" (Discv5.Init.ARM64.bytes .macosNode).toArray
  emit "arm64" "discv5_init.windows.archive" (Discv5.Init.ARM64.archiveBytes true).toArray
  emit "arm64" "discv5_init.windows" (Discv5.Init.ARM64.bytes .windows).toArray
  emit "x86_64" "discv5_init.pool" Discv5.Init.labels.toArray
  emit "x86_64" "discv5_init.linux.archive" (Discv5.Init.X86_64.archiveBytes false false).toArray
  emit "x86_64" "discv5_init.linuxNode" (Discv5.Init.X86_64.bytes .linuxNode).toArray
  emit "x86_64" "discv5_init.unixRunner" (Discv5.Init.X86_64.bytes .unixRunner).toArray
  emit "x86_64" "discv5_init.macos.archive" (Discv5.Init.X86_64.archiveBytes true true).toArray
  emit "x86_64" "discv5_init.macosNode" (Discv5.Init.X86_64.bytes .macosNode).toArray
  emit "x86_64" "discv5_init.windows.archive" (Discv5.Init.X86_64.archiveBytes true false).toArray
  emit "x86_64" "discv5_init.windows" (Discv5.Init.X86_64.bytes .windows).toArray
  emit "riscv64" "discv5_init.pool" Discv5.Init.labels.toArray
  emit "riscv64" "discv5_init.archive" Discv5.Init.RISCV64.archiveBytes.toArray
  emit "riscv64" "discv5_init.linuxNode" (Discv5.Init.RISCV64.bytes .linuxNode).toArray
  emit "riscv64" "discv5_init.linuxRunner" (Discv5.Init.RISCV64.bytes .linuxRunner).toArray
  emit "arm64" "discv5_record_change" Discv5.RecordChange.ARM64.bytes.toArray
  emit "arm64" "discv5_record_change.linux.archive" (Discv5.RecordChange.ARM64.archiveBytes false).toArray
  emit "arm64" "discv5_record_change.macos.archive" (Discv5.RecordChange.ARM64.archiveBytes false).toArray
  emit "arm64" "discv5_record_change.windows.archive" (Discv5.RecordChange.ARM64.archiveBytes true).toArray
  emit "x86_64" "discv5_record_change" Discv5.RecordChange.X86_64.bytes.toArray
  emit "x86_64" "discv5_record_change.linux.archive" (Discv5.RecordChange.X86_64.archiveBytes false).toArray
  emit "x86_64" "discv5_record_change.macos.archive" (Discv5.RecordChange.X86_64.archiveBytes true).toArray
  emit "x86_64" "discv5_record_change.windows.archive" (Discv5.RecordChange.X86_64.archiveBytes true).toArray
  emit "riscv64" "discv5_record_change" Discv5.RecordChange.RISCV64.bytes.toArray
  emit "riscv64" "discv5_record_change.archive" Discv5.RecordChange.RISCV64.archiveBytes.toArray
  emit "arm64" "discv5_record_build.linux.archive" (Discv5.RecordBuild.ARM64.archiveBytes false).toArray
  emit "arm64" "discv5_record_build.macos.archive" (Discv5.RecordBuild.ARM64.archiveBytes false).toArray
  emit "arm64" "discv5_record_build.windows.archive" (Discv5.RecordBuild.ARM64.archiveBytes true).toArray
  emit "x86_64" "discv5_record_build.linux.archive" (Discv5.RecordBuild.X86_64.archiveBytes false).toArray
  emit "x86_64" "discv5_record_build.macos.archive" (Discv5.RecordBuild.X86_64.archiveBytes true).toArray
  emit "x86_64" "discv5_record_build.windows.archive" (Discv5.RecordBuild.X86_64.archiveBytes true).toArray
  emit "riscv64" "discv5_record_build.archive" Discv5.RecordBuild.RISCV64.archiveBytes.toArray
  emit "arm64" "discv5_record_build.linuxNode" (Discv5.RecordBuild.ARM64.bytes .linuxNode).toArray
  emit "arm64" "discv5_record_build.unixRunner" (Discv5.RecordBuild.ARM64.bytes .unixRunner).toArray
  emit "arm64" "discv5_record_build.macosNode" (Discv5.RecordBuild.ARM64.bytes .macosNode).toArray
  emit "arm64" "discv5_record_build.windows" (Discv5.RecordBuild.ARM64.bytes .windows).toArray
  emit "x86_64" "discv5_record_build.linuxNode" (Discv5.RecordBuild.X86_64.bytes .linuxNode).toArray
  emit "x86_64" "discv5_record_build.unixRunner" (Discv5.RecordBuild.X86_64.bytes .unixRunner).toArray
  emit "x86_64" "discv5_record_build.macosNode" (Discv5.RecordBuild.X86_64.bytes .macosNode).toArray
  emit "x86_64" "discv5_record_build.windows" (Discv5.RecordBuild.X86_64.bytes .windows).toArray
  emit "riscv64" "discv5_record_build.linuxNode" (Discv5.RecordBuild.RISCV64.bytes .linuxNode).toArray
  emit "riscv64" "discv5_record_build.linuxRunner" (Discv5.RecordBuild.RISCV64.bytes .linuxRunner).toArray
  emit "arm64" "discv5_id_sign.linux.archive" (Discv5.IDSign.ARM64.archiveBytes false).toArray
  emit "arm64" "discv5_id_sign.macos.archive" (Discv5.IDSign.ARM64.archiveBytes false).toArray
  emit "arm64" "discv5_id_sign.windows.archive" (Discv5.IDSign.ARM64.archiveBytes true).toArray
  emit "x86_64" "discv5_id_sign.linux.archive" (Discv5.IDSign.X86_64.archiveBytes .elf).toArray
  emit "x86_64" "discv5_id_sign.macos.archive" (Discv5.IDSign.X86_64.archiveBytes .macho).toArray
  emit "x86_64" "discv5_id_sign.windows.archive" (Discv5.IDSign.X86_64.archiveBytes .coff).toArray
  emit "riscv64" "discv5_id_sign.archive" Discv5.IDSign.RISCV64.archiveBytes.toArray
  emit "x86_64" "discv5_on_whoareyou.draw" Discv5.OnWhoareyou.X86_64.gate
  emit "arm64" "discv5_on_whoareyou.draw" Discv5.OnWhoareyou.ARM64.gate
  emit "riscv64" "discv5_on_whoareyou.draw" Discv5.OnWhoareyou.RISCV64.gate
  emit "arm64" "crypto_sha256" (Crypto.ARM64.imageWords.flatMap fun w =>
    #[w.toNat.toUInt8, (w.toNat >>> 8).toUInt8, (w.toNat >>> 16).toUInt8, (w.toNat >>> 24).toUInt8])
  emit "x86_64" "crypto_sha256" Crypto.X86_64.image
  emit "riscv64" "crypto_sha256" Crypto.RISCV64.image
  emit "arm64" "crypto_secp256k1_sign" (bytes (SignImage.ARM64.instructions .linux) ++ SignImage.ARM64.returnFetchSuffix)
  emit "arm64" "crypto_secp256k1_verify" (bytes VerifyImage.ARM64.instructions ++ VerifyImage.ARM64.returnFetchSuffix)
  emit "arm64" "crypto_secp256k1_public_key" (bytes PublicKeyImage.ARM64.instructions)
  emit "arm64" "crypto_secp256k1_ecdh" (bytes ECDHImage.ARM64.instructions)
  emit "arm64" "crypto_secp256k1_decompress" (bytes DecompressImage.ARM64.instructions)
  emit "arm64" "crypto_hmac_sha256" (ARM64.entry.image)
  emit "arm64" "crypto_hmac_key" ((KeyProfile.armKey .linux false).image)
  emit "arm64" "crypto_hmac_finish" ((FinishProfile.armFinish .linux false).image)
  emit "x86_64" "crypto_secp256k1_sign" (bytes (SignImage.X86_64.instructions .linux) ++ SignImage.X86_64.returnFetchSuffix)
  emit "x86_64" "crypto_secp256k1_verify" (bytes VerifyImage.X86_64.instructions ++ VerifyImage.X86_64.returnFetchSuffix)
  emit "x86_64" "crypto_secp256k1_public_key" (bytes PublicKeyImage.X86_64.instructions)
  emit "x86_64" "crypto_secp256k1_ecdh" (bytes ECDHImage.X86_64.instructions)
  emit "x86_64" "crypto_secp256k1_decompress" (bytes DecompressImage.X86_64.instructions)
  emit "x86_64" "crypto_hmac_sha256" (X86_64.entry.image)
  emit "x86_64" "crypto_hmac_key" ((KeyProfile.x86Key .linux false).image)
  emit "x86_64" "crypto_hmac_finish" ((FinishProfile.x86Finish .linux false).image)
  emit "riscv64" "crypto_secp256k1_sign" (bytes SignImage.RISCV64.instructions ++ SignImage.RISCV64.returnFetchSuffix)
  emit "riscv64" "crypto_secp256k1_verify" (bytes VerifyImage.RISCV64.instructions ++ VerifyImage.RISCV64.returnFetchSuffix)
  emit "riscv64" "crypto_secp256k1_public_key" (bytes PublicKeyImage.RISCV64.instructions)
  emit "riscv64" "crypto_secp256k1_ecdh" (bytes ECDHImage.RISCV64.instructions)
  emit "riscv64" "crypto_secp256k1_decompress" (bytes DecompressImage.RISCV64.instructions)
  emit "riscv64" "crypto_hmac_sha256" (RISCV64.entry.image ++ EntryProfile.riscvReturnFetchSuffix)
  emit "riscv64" "crypto_hmac_key" (RISCV64.key.image ++ KeyProfile.riscvReturnFetchSuffix)
  emit "riscv64" "crypto_hmac_finish" (RISCV64.finish.image ++ FinishProfile.riscvReturnFetchSuffix)
  emit "arm64" "discv5_id_sign.linuxNode" (Discv5.IDSign.ARM64.bytes .linuxNode).toArray
  emit "arm64" "discv5_id_sign.unixRunner" (Discv5.IDSign.ARM64.bytes .unixRunner).toArray
  emit "arm64" "discv5_id_sign.macosNode" (Discv5.IDSign.ARM64.bytes .macosNode).toArray
  emit "arm64" "discv5_id_sign.windows" (Discv5.IDSign.ARM64.bytes .windows).toArray
  emit "x86_64" "discv5_id_sign.linuxNode" (Discv5.IDSign.X86_64.bytes .linuxNode).toArray
  emit "x86_64" "discv5_id_sign.unixRunner" (Discv5.IDSign.X86_64.bytes .unixRunner).toArray
  emit "x86_64" "discv5_id_sign.macosNode" (Discv5.IDSign.X86_64.bytes .macosNode).toArray
  emit "x86_64" "discv5_id_sign.windows" (Discv5.IDSign.X86_64.bytes .windows).toArray
  emit "riscv64" "discv5_id_sign.linuxNode" (Discv5.IDSign.RISCV64.bytes .linuxNode).toArray
  emit "riscv64" "discv5_id_sign.linuxRunner" (Discv5.IDSign.RISCV64.bytes .linuxRunner).toArray
